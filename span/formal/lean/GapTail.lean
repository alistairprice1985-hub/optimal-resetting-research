import GapRatio
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The shifted Taylor error at every integer m, with the actual factorial. -/
noncomputable section
open Real Nat
namespace BrownianSpan

def taylorSize (m : ℕ) : ℝ :=
  exp ((m:ℝ)/2) * ((m:ℝ)/2)^(2*m) / ((2*m).factorial:ℝ)

def taylorLoss (m : ℕ) : ℝ := (tiltBound m * ((m:ℝ)/2))^2 / 2 * taylorSize m

private theorem expSmall : exp (5/2:ℝ) < 40/3 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)
  calc
    _ = exp (1/20:ℝ) ^ (50:ℕ) := by
      rw [← exp_nat_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h 50
    _ < _ := by norm_num

private theorem expOne : exp 1 < 3 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
  calc
    _ = exp (1/8:ℝ) ^ (8:ℕ) := by
      rw [← exp_nat_mul]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h 8
    _ < _ := by norm_num

private theorem stepFactor {m : ℕ} (hm : 2 ≤ m) :
    exp (1/2:ℝ) * (1+1/(m:ℝ))^(2*m) * ((m:ℝ)+1) / (8*(2*(m:ℝ)+1)) ≤ 1 := by
  have p : 0 < (m:ℝ) := by
    have : 0 < m := by omega
    positivity
  have h : 1+1/(m:ℝ) ≤ exp (1/(m:ℝ)) := by
    rw [add_comm]; exact add_one_le_exp _
  have q : exp (1/2:ℝ) * (1+1/(m:ℝ))^(2*m) ≤ 40/3 := by
    calc
      _ ≤ exp (1/2:ℝ) * exp (1/(m:ℝ))^(2*m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (exp_pos _).le
      _ = exp (5/2:ℝ) := by
        rw [← exp_nat_mul, ← exp_add]
        push_cast
        congr 1
        field_simp
        ring
      _ ≤ _ := expSmall.le
  rw [div_le_one (by positivity)]
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [a,mul_le_mul_of_nonneg_right q (show 0 ≤ (m:ℝ)+1 by positivity)]

private theorem taylorSucc {m : ℕ} (hm : 2 ≤ m) :
    taylorSize (m+1) = taylorSize m *
      (exp (1/2:ℝ) * (1+1/(m:ℝ))^(2*m) * ((m:ℝ)+1) / (8*(2*(m:ℝ)+1))) := by
  have h : 0 < m := by omega
  have p : 0 < (m:ℝ) := by positivity
  have k : 0 < ((2*m).factorial:ℝ) := by exact_mod_cast factorial_pos _
  unfold taylorSize
  rw [Nat.cast_succ, show exp (((m:ℝ)+1)/2) = exp ((m:ℝ)/2) * exp (1/2) by rw [add_div, exp_add], show 2*(m+1)=2*m+2 by omega, pow_add,
    factorial_succ, factorial_succ]
  push_cast
  rw [show ((m:ℝ)+1)/2 = ((m:ℝ)/2)*(1+1/(m:ℝ)) by field_simp,
    mul_pow]
  field_simp
  <;> ring

theorem taylorSizeSmall {m : ℕ} (hm : 2 ≤ m) : taylorSize m < 1/8 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h := expOne
    norm_num [taylorSize, factorial]
    linarith
  | succ m hm ih =>
    rw [taylorSucc hm]
    have p : 0 ≤ taylorSize m := by unfold taylorSize; positivity
    exact lt_of_le_of_lt (mul_le_of_le_one_right p (stepFactor hm)) ih

theorem taylorLossSmall {m : ℕ} (hm : 2 ≤ m) : taylorLoss m < 0.007 := by
  unfold taylorLoss
  rw [← mul_div_assoc, tiltTimes hm]
  linarith only [taylorSizeSmall hm]

#print axioms taylorLossSmall
end BrownianSpan
