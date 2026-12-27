import HighPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {v w : Nat → R}

/-- Taylor coefficient of the finite product at t. -/
def coef (v : Nat → R) (t : R) : Nat → Nat → R
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => coef v t n 0 * factor v t n
  | n+1,j+1 => coef v t n (j+1) * factor v t n + v n * coef v t n j

/-- Coefficients of (product - 1)/t, obtained by telescoping. -/
def diffCoef (v : Nat → R) (t : R) : Nat → Nat → R
  | 0,_ => 0
  | n+1,j => diffCoef v t n j + v n * coef v t n j

theorem coef_zero : coef v t n 0 = prod (factor v t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coef,prod,ih]

theorem diff_zero : 1+t*diffCoef v t n 0 = prod (factor v t) n := by
  induction n with
  | zero => simp only [diffCoef,prod]; grind
  | succ n ih =>
    rw [diffCoef,coef_zero,prod,←ih]
    unfold factor; grind

theorem factor_one (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (n : Nat) :
    1 ≤ factor v t n := by
  have := mul_nonneg ht (h n)
  unfold factor; grind

theorem coef_nn (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (n j : Nat) : 0 ≤ coef v t n j := by
  induction n generalizing j with
  | zero => cases j <;> simp only [coef] <;> grind
  | succ n ih =>
    have e : 0 ≤ factor v t n := by have := factor_one h ht n; grind
    cases j with
    | zero => rw [coef]; exact mul_nonneg (ih 0) e
    | succ j =>
      rw [coef]
      have := mul_nonneg (ih (j+1)) e
      have := mul_nonneg (h n) (ih j)
      grind

theorem diff_nn (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (n j : Nat) : 0 ≤ diffCoef v t n j := by
  induction n with
  | zero => rw [diffCoef]; grind
  | succ n ih =>
    rw [diffCoef]
    have := mul_nonneg (h n) (coef_nn h ht n j)
    grind

structure Major (v w : Nat → R) (t s : R) : Prop where
  one : ∀ i, 1 ≤ w i
  dom : ∀ i, factor v t i ≤ w i * factor v s i

theorem Major.step (m : Major v w t s) (n : Nat) : prod w n ≤ prod w (n+1) := by
  have hn : 0 ≤ prod w n := prod_nn (fun i _ => by have := m.one i; grind)
  have := mul_le_mul_of_nonneg_left (m.one n) hn
  rw [prod]; grind

theorem compare (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (m : Major v w t s) (n j : Nat) : coef v t n j ≤ prod w n * coef v s n j := by
  induction n generalizing j with
  | zero => cases j <;> simp only [coef,prod] <;> grind
  | succ n ih =>
    have e : 0 ≤ factor v t n := by have := factor_one h ht n; grind
    have base := fun j => Count.product (coef_nn h ht n j) e (ih j) (m.dom n)
    cases j with
    | zero => have := base 0; rw [coef,coef,prod]; grind
    | succ j =>
      have p := base (j+1)
      have q := le_trans (ih j) (mul_le_mul_of_nonneg_right (m.step n) (coef_nn h hs n j))
      have g := mul_le_mul_of_nonneg_left q (h n)
      rw [coef,coef,prod]
      rw [prod] at g
      grind

theorem compareDiff (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (m : Major v w t s) (n j : Nat) : diffCoef v t n j ≤ prod w n * diffCoef v s n j := by
  induction n with
  | zero => simp only [diffCoef]; grind
  | succ n ih =>
    have p := le_trans ih (mul_le_mul_of_nonneg_right (m.step n) (diff_nn h hs n j))
    have q := le_trans (compare h ht hs m n j)
      (mul_le_mul_of_nonneg_right (m.step n) (coef_nn h hs n j))
    have g := mul_le_mul_of_nonneg_left q (h n)
    rw [diffCoef,diffCoef]; grind

#print axioms compareDiff

end High
