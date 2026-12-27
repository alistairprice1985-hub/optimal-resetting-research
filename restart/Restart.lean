import Std
open Std
open Lean.Grind Lean.Grind.OrderedRing
namespace Restart
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem nonnegPow {r : R} (hr : 0 ≤ r) (n : Nat) : 0 ≤ r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg ih hr

theorem stateBound {r c C t y : R} {m n : Nat} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hc : 0 ≤ c) (hm : m ≤ n) (hlo : c*r^m ≤ y) (hhi : y ≤ C*t) :
    c*r^n ≤ C*t := by
  induction hm with
  | refl => grind
  | @step k _ ih =>
    have h := mul_le_mul_of_nonneg_left hu (nonnegPow hr k)
    have h' := mul_le_mul_of_nonneg_left h hc
    rw [Semiring.pow_succ]
    grind

/-- Write L = A'/A. At a stationary point with a nonpositive objective
gap, control the error in (n+1) r^n = t. No limit operations are assumed. -/
theorem sharpEstimate {r t K L : R} (n : Nat) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hl : -K ≤ L) (hh : L ≤ K)
    (gap : r^n ≤ t*(1+r))
    (stationary : ((n : R)+1)*r^n - t*(1+2*r) = r*(r^n-t*(1+r))*L) :
    r^n ≤ 2*t ∧
    -((2+2*K)*r*t) ≤ ((n : R)+1)*r^n-t ∧
    ((n : R)+1)*r^n-t ≤ (2+2*K)*r*t := by
  have h1 := mul_le_mul_of_nonneg_left hu ht
  have h2 := nonnegPow hr n
  have h3 : 0 ≤ t*(1+r)-r^n := by grind
  have h4 : t*(1+r)-r^n ≤ 2*t := by grind
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hr hk)
  have h6 := mul_le_mul_of_nonneg_left hl (mul_nonneg hr h3)
  have h7 := mul_le_mul_of_nonneg_left hh (mul_nonneg hr h3)
  have h8 := mul_nonneg hr ht
  grind
end Restart
#print axioms Restart.stateBound
#print axioms Restart.sharpEstimate

/-- Clearing denominators in the coefficient norm bound for ε = 16^(-(n+1)). -/
theorem perturbationBudget (n : Nat) (hn : n ≥ 1) :
    (2^(n+3)+4)*2^(n+1)+1 < 16^(n+1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    have prev := ih (by omega)
    rw [Nat.pow_succ 2 (k+3), Nat.pow_succ 2 (k+1), Nat.pow_succ 16 (k+1)]
    have p : 0 ≤ 2^(k+3)*2^(k+1) := Nat.zero_le _
    grind
#print axioms perturbationBudget
