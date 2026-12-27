import PhysicalLog
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

/-- Finite truncation of the Euler product. Each exponent starts at one. -/
def tail (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => tail u n * (1-u^(n+1))

theorem tailPos (p : 0<u) (l : u<1) (n : ℕ) : 0<tail u n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    exact mul_pos ih (sub_pos.mpr (pow_lt_one₀ p.le l (by omega)))

theorem term (p : 0<u) (h : u^m≤1/2) (n : ℕ) :
    1-u^(n+1)≤(1-u^(m+n+1))^2 := by
  rw [Nat.add_assoc,pow_add u m]
  have j:=mul_le_mul_of_nonneg_right h (pow_nonneg p.le (n+1))
  nlinarith [sq_nonneg (u^m*u^(n+1))]

theorem tailSplit (p : 0<u) (l : u<1) (h : u^m≤1/2) (n : ℕ) :
    tail u n * (tail u m)^2 ≤ (tail u (m+n))^2 := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,←Nat.add_assoc,tail,mul_pow]
    rw [mul_right_comm]
    exact mul_le_mul ih (term p h n) (sub_nonneg.mpr
      (pow_le_one₀ p.le l.le)) (sq_nonneg _)

theorem tailDec (p : 0<u) (l : u<1) (n m : ℕ) : tail u (n+m)≤tail u n := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [←Nat.add_assoc,tail]
    exact le_trans (mul_le_of_le_one_right (tailPos p l _).le
      (sub_le_self 1 (pow_nonneg p.le _))) ih

theorem tailBound (p : 0<u) (l : u<1) (h : u^m≤1/2) (n : ℕ) :
    (tail u m)^2 ≤ tail u n := by
  have e:=tailSplit p l h n
  rw [Nat.add_comm] at e
  have j:=pow_le_pow_left₀ (tailPos p l (n+m)).le (tailDec p l n m) 2
  rw [sq (tail u n)] at j
  exact (mul_le_mul_iff_right₀ (tailPos p l n)).mp (le_trans e j)
#print axioms tailBound

end Spacing

end RealRestart
