import SwitchEvents
import FixedComplete
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}


def Cube (X : Nat → R) := ∀ i, 0 ≤ X i ∧ X i ≤ 1

def Close (X Y : Nat → R) (r : R) := ∀ i, -r ≤ X i-Y i ∧ X i-Y i ≤ r

theorem Close.symm (h : Close X Y r) : Close Y X r := by
  intro i; have := h i; grind

theorem scalarRoot (hc : CompleteUnit R) (f : R → R) (hp : f 0≤0) (hu : 0≤f 1)
    (sp : 0<s) (v : ∀ x y, 0≤y → y≤x → x≤1 → f x-f y≤s*(x-y)) :
    ∃ x, 0≤x ∧ x≤1 ∧ f x=0 := by
  let S := fun x => 0≤x ∧ x≤1 ∧ f x≤0
  have z : S 0 := ⟨le_refl _,zero_le_one,hp⟩
  obtain ⟨t,up,low⟩ := hc S z (fun _ h => ⟨h.1,h.2.1⟩)
  have a := up _ z
  have b := low 1 (fun _ h => h.2.1)
  refine ⟨t,a,b,?_⟩
  by_cases p : 0<f t
  · obtain ⟨d,dp,j,k⟩ := smaller (mul_pos p (inv_pos_iff.mpr sp)) (mul_pos p (inv_pos_iff.mpr sp))
    have e := (lt_mul_inv_iff_mul_lt _ _ sp).mp j
    have := low (t-d) (by
      intro x h
      have l := up x h
      have := v t x h.1 l b
      have w := h.2.2
      apply (mul_le_mul_iff_of_pos_left sp).mp; grind)
    grind
  by_cases p : f t<0
  · have l : t<1 := by by_cases k : t=1 <;> grind
    obtain ⟨d,dp,j,k⟩ := smaller (mul_pos (show 0< -f t by grind) (inv_pos_iff.mpr sp))
      (show 0<1-t by grind)
    have e := (lt_mul_inv_iff_mul_lt _ _ sp).mp j
    have := v (t+d) t a (by grind) (by grind)
    have := up (t+d) ⟨by grind,by grind,by grind⟩
    grind
  grind

def iterate (F : (Nat → R) → Nat → R) : Nat → Nat → R
| 0 => fun _ => 0
| n+1 => F (iterate F n)

theorem contraction (hc : CompleteUnit R) (F : (Nat → R) → Nat → R)
    (maps : ∀ X, Cube X → Cube (F X))
    (shrinks : ∀ X Y, Cube X → Cube Y → ∀ r, 0≤r → Close X Y r →
      ∀ i, 2*(F X i-F Y i) ≤ r) :
    ∃ X, Cube X ∧ F X=X := by
  let u := iterate F
  let b := Fixed.halves (1:R)
  have q : Fixed.Halves b := Fixed.halvesOk zero_lt_one
  have a (n : Nat) : Cube (u n) := by
    induction n with
    | zero => exact fun _ => ⟨le_refl _,zero_le_one⟩
    | succ n ih => exact maps _ ih
  have e (n : Nat) : Close (u (n+1)) (u n) (b n) := by
    induction n with
    | zero =>
      have k : b 0=1 := by unfold b Fixed.halves; rw [Semiring.pow_zero]; grind
      intro i; rw [k]; have := a 1 i; have := a 0 i; grind
    | succ n ih =>
      intro i
      have j := shrinks _ _ (a (n+1)) (a n) _ (le_of_lt (q.pos n)) ih i
      have k := shrinks _ _ (a n) (a (n+1)) _ (le_of_lt (q.pos n)) ih.symm i
      have := q.half n
      change 2*(u (n+2) i-u (n+1) i) ≤ _ at j
      change 2*(u (n+1) i-u (n+2) i) ≤ _ at k
      grind
  have t (i : Nat) := Fixed.scalar hc q (fun n => u n i) (fun n => e n i)
  let X := fun i => Classical.choose (t i)
  have l (n : Nat) : Close X (u n) (2*b n) := fun i => Classical.choose_spec (t i) n
  have u1 (i : Nat) : X i≤1 := by
    have z := Fixed.vanishes hc (B:=(1:R)) (C:=2) (a:=X i-1) zero_lt_one (by grind)
      (by intro n; have := l n i; have := a n i; unfold b at *; grind)
    grind
  have u0 (i : Nat) : 0≤X i := by
    have z := Fixed.vanishes hc (B:=(1:R)) (C:=2) (a:=-X i) zero_lt_one (by grind)
      (by intro n; have := l n i; have := a n i; unfold b at *; grind)
    grind
  have k : Cube X := fun i => ⟨u0 i,u1 i⟩
  refine ⟨X,k,?_⟩
  funext i
  have w (n : Nat) : -(2*b n)≤F X i-X i ∧ F X i-X i≤2*b n := by
    have p : 0 ≤ 2*b n := by have := q.pos n; grind
    have y := shrinks _ _ k (a n) _ p (l n) i
    have z := shrinks _ _ (a n) k _ p (l n).symm i
    change 2*(F X i-u (n+1) i) ≤ _ at y
    change 2*(u (n+1) i-F X i) ≤ _ at z
    have := l (n+1) i; have := q.half n; grind
  have := Fixed.vanishes hc (B:=(1:R)) (C:=2) (a:=F X i-X i) zero_lt_one (by grind)
    (by intro n; have := w n; unfold b at *; grind)
  have := Fixed.vanishes hc (B:=(1:R)) (C:=2) (a:=X i-F X i) zero_lt_one (by grind)
    (by intro n; have := w n; unfold b at *; grind)
  grind

#print axioms contraction
end Switch.Design
