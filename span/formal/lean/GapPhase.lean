import GapSinc
import GapRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Uniform amplitude and phase estimates for the normalization calculation. -/
noncomputable section
open Real
namespace BrownianSpan

theorem atanUpper {x : ℝ} (h : 0 ≤ x) : arctan x ≤ x := by
  have hm : Monotone (fun y : ℝ => y - arctan y) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun y : ℝ => 1 - 1 / (1+y^2))
    · intro y
      exact (hasDerivAt_id' y).sub (hasDerivAt_arctan y)
    · intro y
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < 1+y^2)).mpr
        (by linarith [sq_nonneg y]))
  have r := hm h
  simpa [sub_nonneg] using r

theorem atanLower {x : ℝ} (h : 0 ≤ x) : x - x^3 / 3 ≤ arctan x := by
  have hm : Monotone (fun y : ℝ => arctan y - (y - y^3 / 3)) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun y : ℝ => 1 / (1+y^2) - (1 - 3*y^2/3))
    · intro y
      simpa using (hasDerivAt_arctan y).sub
        ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 3))
    · intro y
      change 0 ≤ 1 / (1+y^2) - (1 - 3*y^2/3)
      rw [sub_nonneg, le_div_iff₀ (by positivity : 0 < 1+y^2)]
      nlinarith [sq_nonneg (y^2)]
  have r := hm h
  simpa [sub_nonneg] using r

def phase (m : ℕ) : ℝ := tiltBound m * (m/2:ℝ) + 2*(m:ℝ)*arctan (tiltBound m)
def amplitude (m : ℕ) : ℝ := 1/(1+(tiltBound m)^2)^m

theorem phaseEstimates {m : ℕ} (hm : 2 ≤ m) :
    1.602 ≤ phase m ∧ phase m ≤ 1.65 := by
  have p := tiltPositive hm
  have h : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have r := tiltTimes hm
  have hs := pow_le_pow_left₀ p.le (tiltSmall hm) 2
  have hp : (m:ℝ) * tiltBound m ^ 3 ≤ (33/50)*(0.33)^2 := by
    calc
      _ = tiltBound m * (m:ℝ) * tiltBound m ^ 2 := by ring
      _ ≤ _ := by rw [r]; exact mul_le_mul_of_nonneg_left hs (by norm_num)
  unfold phase
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (atanLower p.le) h,r,hp]
  · linarith only [mul_le_mul_of_nonneg_left (atanUpper p.le) h,r]

theorem phaseNegative {m : ℕ} (hm : 2 ≤ m) : cos (phase m) < -0.03 := by
  obtain ⟨h₁,h₂⟩ := phaseEstimates hm
  let x := phase m - π/2
  have p : 0.031 ≤ x := by dsimp [x]; linarith [pi_lt_d4]
  have q : x ≤ 0.08 := by dsimp [x]; linarith [pi_gt_d2]
  have h : 0 ≤ x := by linarith
  have hs := cubicSin h
  have ht := pow_le_pow_left₀ h q 3
  rw [show phase m = x + π/2 by dsimp [x]; ring, cos_add_pi_div_two]
  linarith only [hs, ht, p]

theorem amplitudeLarge {m : ℕ} (hm : 2 ≤ m) : 0.78 < amplitude m := by
  have p := tiltPositive hm
  have hs : (m:ℝ) * tiltBound m ^ 2 ≤ (33/50)*0.33 := by
    calc
      _ = tiltBound m * (m:ℝ) * tiltBound m := by ring
      _ ≤ _ := by rw [tiltTimes hm]; exact mul_le_mul_of_nonneg_left (tiltSmall hm) (by norm_num)
  unfold amplitude
  calc
    (0.78:ℝ) < -((m:ℝ)*tiltBound m^2)+1 := by linarith
    _ ≤ _ := add_one_le_exp _
    _ = 1 / ((exp (tiltBound m ^ 2)) ^ m) := by rw [exp_neg, exp_nat_mul, one_div]
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using add_one_le_exp (tiltBound m^2)

theorem phaseLoss {m : ℕ} (hm : 2 ≤ m) :
    amplitude m * cos (phase m) < -0.0234 := by
  have h := amplitudeLarge hm
  linarith only [h,mul_lt_mul_of_pos_left (phaseNegative hm) (by linarith : 0 < amplitude m)]

#print axioms phaseLoss
end BrownianSpan
