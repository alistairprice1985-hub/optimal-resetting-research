import Taylor
import CorrectLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
open Correct

theorem total (h : High.Sum a x) (l : ∀ i,0≤a i) : Lim (partialSum a) x := by
  intro d hd
  obtain ⟨t,p,i,_⟩ := smaller hd hd
  obtain ⟨m,u⟩ := h.approx l p
  refine ⟨m,?_⟩
  intro i k
  have := u i k;have := h.1 i
  unfold DiskProof.Close
  grind

def weighted (a : Nat→R) (i : Nat) : R := (i:R)*a i
theorem weightEq (a : Nat→R) (r : R) (n : Nat) :
    partialSum (weighted (term a r)) n=r*partialSum (dterm a r) n := by
  induction n with
  | zero => simp only [partialSum];grind
  | succ n ih =>
    rw [partialSum,partialSum,ih]
    unfold weighted term dterm
    cases n with
    | zero => rw [Semiring.natCast_zero,md];grind
    | succ n => rw [md,Semiring.pow_succ];grind

theorem scaled (p : Entire a) (l : 0<r) (q : Represents (delta a) A) :
    Lim (partialSum (weighted (term a r))) (r*A r) := by
  have i : ∀ k,0≤dterm a r k := by
    intro k
    apply mul_nonneg (p.nn k)
    cases k with
    | zero => exact le_refl _
    | succ k => exact mul_nonneg (le_of_lt (cast_pos _)) (High.pow_nn (le_of_lt l) _)
  exact ((Lim.const r).mul (total (unshift (q r (le_of_lt l))) i)).congr
    (fun k=>(weightEq a r k).symm) rfl

theorem partialDiff (a c : Nat→R) (n : Nat) :
    partialSum (fun i=>a i-c i) n=partialSum a n-partialSum c n := by
  induction n with
  | zero => simp only [partialSum];grind
  | succ n ih => rw [partialSum,partialSum,partialSum,ih];grind

theorem partialWeighted (a c : Nat→R) (n : Nat) :
    partialSum (weighted (fun i=>a i-c i)) n=partialSum (weighted a) n-partialSum (weighted c) n := by
  induction n with
  | zero => simp only [partialSum];grind
  | succ n ih => rw [partialSum,partialSum,partialSum,ih];unfold weighted;grind
end Variation
