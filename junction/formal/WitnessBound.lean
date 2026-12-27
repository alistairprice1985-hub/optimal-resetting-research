import BridgeFull
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

/-- Two-sided bound, with all denominators cleared in applications. -/
def Abs (x A : R) := -A ≤ x ∧ x ≤ A

theorem Abs.nn (e : Abs x A) : 0 ≤ A := by unfold Abs at e; grind
theorem Abs.ofNonneg (e : 0 ≤ x) (h : x ≤ A) : Abs x A := by unfold Abs; grind
theorem Abs.zero : Abs (0:R) 0 := by unfold Abs; grind
theorem Abs.neg (e : Abs x A) : Abs (-x) A := by unfold Abs at *; grind
theorem Abs.up (e : Abs x A) (h : A ≤ B) : Abs x B := by unfold Abs at *; grind
theorem Abs.add (e : Abs x A) (h : Abs y B) : Abs (x+y) (A+B) := by
  unfold Abs at *; grind
theorem Abs.sub (e : Abs x A) (h : Abs y B) : Abs (x-y) (A+B) := by
  unfold Abs at *; grind
theorem Abs.scale (e : Abs x A) (h : 0 ≤ c) : Abs (c*x) (c*A) := by
  have q := mul_le_mul_of_nonneg_left e.1 h
  exact ⟨by grind,mul_le_mul_of_nonneg_left e.2 h⟩
theorem Abs.mul (e : Abs x A) (h : Abs y B) : Abs (x*y) (A*B) := by
  have t := e.nn
  have l := mul_le_mul_of_nonneg_left h.1 t
  have p := mul_le_mul_of_nonneg_left h.2 t
  by_cases a : 0 ≤ y
  · have s := mul_le_mul_of_nonneg_right e.1 a
    have q := mul_le_mul_of_nonneg_right e.2 a
    unfold Abs; grind
  have s := mul_le_mul_of_nonneg_right e.1 (show 0 ≤ -y by grind)
  have q := mul_le_mul_of_nonneg_right e.2 (show 0 ≤ -y by grind)
  unfold Abs; grind
theorem Abs.drop (e : Abs (c*x) (c*A)) (h : 0 < c) : Abs x A := by
  exact ⟨(mul_le_mul_iff_of_pos_left h).mp (by have := e.1; grind),
    (mul_le_mul_iff_of_pos_left h).mp e.2⟩
theorem Abs.relax (e : Abs (c*x) A) (h : 1 ≤ c) : Abs x A := by
  have t := mul_le_mul_of_nonneg_right h e.nn
  exact (e.up (show A ≤ c*A by grind)).drop (by grind)
theorem Abs.rewrite (e : Abs x A) (p : x=y) (q : A=B) : Abs y B := p ▸ q ▸ e
theorem Abs.plus (e : Abs (x+y) A) (h : Abs y B) : Abs x (A+B) := by
  unfold Abs at *; grind
theorem Abs.flip (e : Abs (x-y) A) (h : Abs y B) : Abs x (A+B) := by
  unfold Abs at *; grind

open Moments
theorem sumAbs {f a : Nat → R} (p : ∀ i, i<n → Abs (f i) (a i)) :
    Abs (partialSum f n) (partialSum a n) := by
  induction n with
  | zero => exact Abs.zero
  | succ n ih => exact (ih (fun i hi => p i (by omega))).add (p n (by omega))

theorem split (f : Nat → R) (n : Nat) :
    partialSum f (n+1) = f 0+partialSum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n ih => rw [partialSum,ih,partialSum,Semiring.add_assoc]

theorem sum_mul (f : Nat → R) (n : Nat) (a : R) :
    partialSum (fun i => f i*a) n=partialSum f n*a := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n ih => rw [partialSum,ih,partialSum]; grind

theorem sumEqual {f g : Nat → R} (e : ∀ i, i<n → f i=g i) :
    partialSum f n=partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSum,partialSum,ih (fun i hi => e _ (by omega)),e n (by omega)]

#print axioms sumAbs

end Witness
