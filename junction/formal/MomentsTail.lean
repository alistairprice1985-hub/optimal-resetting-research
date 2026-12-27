import Moments
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem pow_mul_base (a b : R) (m : Nat) :
    (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ m h => rw [Semiring.pow_succ,h,Semiring.pow_succ,Semiring.pow_succ]; grind

theorem pow_mul_exp (a : R) (m k : Nat) :
    (a^m)^k = a^(m*k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ k h => rw [Semiring.pow_succ,h,Nat.mul_succ,Semiring.pow_add]

theorem pow_le {a b : R} (ha : 0 < a) (h : a ≤ b) (k : Nat) : a^k ≤ b^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; exact le_refl _
  | succ k ih =>
    have hp := power_pos (lt_of_lt_of_le ha h) k
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih (by grind))
      (mul_le_mul_of_nonneg_left h (by grind))

theorem pow_reflect {a : R} {m n : Nat} (ha : 1 < a) (h : a^m ≤ a^n) : m ≤ n := by
  by_cases l : m ≤ n
  · exact l
  have pos := zero_lt_one (R:=R)
  have ge : ∀ k : Nat, 1 ≤ a^k := by
    intro k
    induction k with
    | zero => rw [Semiring.pow_zero]; grind
    | succ k ih =>
      have := mul_le_mul_of_nonneg_right ih (show 0 ≤ a by grind)
      rw [Semiring.pow_succ]; grind
  let t := m - n - 1
  have e : m = n+(t+1) := by unfold t; omega
  have u := mul_le_mul_of_nonneg_right (ge t) (show 0 ≤ a by grind)
  have v : 1 < a^(t+1) := by rw [Semiring.pow_succ]; grind
  have w := mul_lt_mul_of_pos_left v (power_pos (show 0 < a by grind) n)
  rw [e,Semiring.pow_add] at h
  grind

/-- U=AK. The lower bound here is the survival comparison, cleared
    of the factor 10^(-12) K^(-3)/(1+L) with L = π√(8AK). -/
def Tail (g : Nat → R → R) (n : Nat) (b U K L : R) :=
  (4*U)^(n+1) ≤ (1000000000000*K^3*(1+L))*g n b

variable {g : Nat → R → R} {n p : Nat} {b U K L : R}

theorem obstruction (hU : 0 < U) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (hi : g n b ≤ U^(n+1)) (lo : Tail g n b U K L) :
    (4:R)^(n+1) ≤ 1000000000000*K^3*(1+L) := by
  have hk := power_pos (show 0 < K by grind) 3
  have hc := mul_pos (show (0:R) < 1000000000000 by grind) hk
  have hd := mul_pos hc (show 0 < 1+L by grind)
  have v := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1000000000000*K^3*(1+L) by grind)
  unfold Tail at lo
  rw [pow_mul_base] at lo
  exact (mul_le_mul_iff_of_pos_right (power_pos hU (n+1))).mp (le_trans lo v)

theorem dyadic (hK : 1 ≤ K) (hL : L ≤ 1023*K) (hp : K ≤ (2:R)^p)
    (h : (4:R)^(n+1) ≤ 1000000000000*K^3*(1+L)) : n ≤ 2*p+24 := by
  have hk := power_pos (show 0 < K by grind) 3
  have hc := mul_pos (show (0:R) < 1000000000000 by grind) hk
  have a := mul_le_mul_of_nonneg_left (show 1+L ≤ 1024*K by grind)
      (show 0 ≤ 1000000000000*K^3 by grind)
  have h4 := power_pos (show 0 < K by grind) 4
  have c : (1000000000000:R)*K^3*(1024*K) ≤ (2:R)^50*K^4 := by
    rw [show (2:R)^50 = 1125899906842624 by grind,Semiring.pow_succ]
    rw [Semiring.pow_succ] at h4
    grind
  have u := mul_le_mul_of_nonneg_left (pow_le (show 0 < K by grind) hp 4)
    (show (0:R) ≤ 2^50 by grind)
  have w := le_trans h (le_trans a (le_trans c u))
  rw [show (4:R) = 2^2 by grind,pow_mul_exp,pow_mul_exp,←Semiring.pow_add] at w
  have := pow_reflect (show (1:R) < 2 by grind) w
  omega

end Moments
