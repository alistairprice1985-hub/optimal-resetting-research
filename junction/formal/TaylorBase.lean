import MixBase
import ShortJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a : Nat → R} {r h m : R}

def term (a : Nat → R) (r : R) (i : Nat) := a i*r^i
def delta (a : Nat → R) (i : Nat) := a (i+1)*((i+1:Nat):R)
def md (r : R) : Nat → R
  | 0 => 0
  | n+1 => ((n+1:Nat):R)*r^n

def dterm (a : Nat → R) (r : R) (i : Nat) := a i * md r i

structure Entire (a : Nat → R) : Prop where
  nn : ∀ i, 0 ≤ a i
  bound : ∀ r, 0 ≤ r → ∃ m, ∀ n, Moments.partialSum (term a r) n ≤ m

theorem Entire.pos (p : Entire a) (hr : 0 ≤ r) (i : Nat) : 0 ≤ term a r i :=
  mul_nonneg (p.nn i) (High.pow_nn hr i)

theorem md_zero (r : R) : md r 0 = 0 := rfl

theorem md_succ (r : R) (n : Nat) : md r (n+1) = r^n+r*md r n := by
  cases n with
  | zero => rw [md,md,Semiring.natCast_succ,Semiring.natCast_zero]; grind
  | succ n =>
    rw [md,md,Semiring.natCast_succ,Semiring.pow_succ]
    grind

theorem md_bound (hr : 0 ≤ r) (n : Nat) :
    0 ≤ md r n ∧ md r n ≤ (r+1)^n ∧ r^n ≤ (r+1)^n := by
  induction n with
  | zero => rw [md,Semiring.pow_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih.2.1 hr
    have k := mul_le_mul_of_nonneg_left ih.2.2 hr
    have z := High.pow_nn hr n
    have t := mul_nonneg hr ih.1
    rw [md_succ,Semiring.pow_succ,Semiring.pow_succ]
    grind

theorem md_err (hr : 0 ≤ r) (hh : 0 ≤ r+h) (hu : h ≤ 1) (n : Nat) :
    0 ≤ (r+h)^n-r^n-h*md r n ∧
    (r+h)^n-r^n-h*md r n ≤ h^2*((r+1)+1)^n := by
  induction n with
  | zero =>
    simp only [md,Semiring.pow_zero]
    have := sq_nonneg (a:=h)
    grind
  | succ n ih =>
    have t := md_bound hr n
    have b := (md_bound (show 0 ≤ r+1 by grind) n).2.2
    have low := mul_nonneg hh ih.1
    have k := mul_le_mul_of_nonneg_left ih.2 hh
    have l := mul_le_mul_of_nonneg_left (le_trans t.2.1 b) (sq_nonneg (a:=h))
    have z := mul_nonneg (sq_nonneg (a:=h)) t.1
    have e := mul_le_mul_of_nonneg_right hu (le_trans ih.1 ih.2)
    simp only [md_succ,Semiring.pow_succ,Semiring.pow_zero]
    grind

theorem partial_shift (n : Nat) (a : Nat → R) (r : R) :
    Moments.partialSum (dterm a r) (n+1) = Moments.partialSum (term (delta a) r) n := by
  induction n with
  | zero => simp only [Moments.partialSum,dterm,md]; grind
  | succ n ih =>
    rw [Moments.partialSum,ih,Moments.partialSum]
    unfold dterm term delta
    rw [md]; grind

theorem Entire.derived (p : Entire a) : Entire (delta a) := by
  refine ⟨fun i => mul_nonneg (p.nn _) (Moments.cast_nn _),?_⟩
  intro r hr
  obtain ⟨m,b⟩ := p.bound (r+1) (by grind)
  refine ⟨m,fun n => ?_⟩
  rw [←partial_shift]
  apply le_trans _ (b (n+1))
  apply Count.sum_mono
  intro i _
  exact mul_le_mul_of_nonneg_left (md_bound hr i).2.1 (p.nn i)

theorem Entire.value (hc : CompleteUnit R) (p : Entire a) (hr : 0 ≤ r) :
    ∃ x, High.Sum (term a r) x := by
  obtain ⟨m,b⟩ := p.bound r hr
  have d : Mix.Data (term a r) (fun _ => 0) 0 m := ⟨p.pos hr,by intros; grind,b⟩
  exact Mix.boundedSum hc d zero_le_one (p.pos hr) (by intro i; grind)

theorem unshift (s : High.Sum (term (delta a) r) m) : High.Sum (dterm a r) m := by
  constructor
  · intro n
    cases n with
    | zero => exact s.1 0
    | succ n => rw [partial_shift]; exact s.1 n
  intro x l
  exact s.2 x (fun n => by rw [←partial_shift]; exact l _)

#print axioms md_err
#print axioms Entire.derived
#print axioms Entire.value
end Short.Taylor
