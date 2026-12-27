import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds for the signed sinc weight in the finite construction. -/

noncomputable section
open Real
namespace BrownianSpan

theorem cubicSin {x : ℝ} (hx : 0 ≤ x) : x - x^3 / 6 ≤ sin x := by
  have hm : Monotone (fun y : ℝ => sin y - y + y^3 / 6) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun y : ℝ => cos y - 1 + 3 * y^2 / 6)
    · intro y
      simpa using ((hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
        (((hasDerivAt_id' y).pow 3).div_const 6)
    · intro y
      have hs := abs_sin_le_abs (x:=y/2)
      have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs, sq_abs] at ht
      have hcos := cos_two_mul' (y/2)
      rw [show 2 * (y/2) = y by ring] at hcos
      change 0 ≤ cos y - 1 + 3*y^2/6
      nlinarith only [ht, hcos, sin_sq_add_cos_sq (y/2)]
  have h := hm hx
  simp only [sin_zero] at h
  linarith

private theorem sinHalf {x : ℝ} (hx : 0 ≤ x) (h : x ≤ π/2) :
    x - x^2/π ≤ sin x := by
  have p := pi_pos
  have h₁ : x * π ≤ 6 := by
    nlinarith [pi_lt_d4, mul_le_mul_of_nonneg_right h p.le]
  refine le_trans ?_ (cubicSin hx)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)]

theorem sincLower {z : ℝ} (hz : 0 ≤ z) : 1-z/π ≤ sinc z := by
  rcases eq_or_lt_of_le hz with rfl | hp
  · simp
  rw [sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
  rw [show (1-z/π)*z = z-z^2/π by ring]
  by_cases h : z ≤ π/2
  · exact sinHalf hp.le h
  by_cases k : z ≤ π
  · have ht := sinHalf (sub_nonneg.mpr k) (by linarith : π-z ≤ π/2)
    rw [sin_pi_sub, show π-z-(π-z)^2/π = z-z^2/π by
      have := pi_pos
      field_simp
      <;> ring] at ht
    exact ht
  have h₁ := sin_le (sub_nonneg.mpr (le_of_not_ge k))
  rw [sin_sub_pi] at h₁
  have hp' := pi_pos
  refine le_trans (b := -(z-π)) ?_ (by linarith)
  field_simp
  nlinarith [sq_nonneg (z-π)]

theorem sincAnti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    sinc y ≤ sinc x := by
  rcases eq_or_lt_of_le hx with rfl | h
  · rw [sinc_zero]
    exact sinc_le_one y
  have h₁ := lt_of_lt_of_le h hxy
  have k : x/y ≤ 1 := (div_le_one h₁).mpr hxy
  have h₂ := strictConcaveOn_sin_Icc.concaveOn.2
    (show y ∈ Set.Icc 0 π from ⟨h₁.le,hy⟩)
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (div_nonneg h.le h₁.le) (sub_nonneg.mpr k) (show x/y + (1-x/y) = 1 by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero, div_mul_cancel₀ _ h₁.ne'] at h₂
  rw [sinc_of_ne_zero h.ne', sinc_of_ne_zero h₁.ne', le_div_iff₀ h]
  convert h₂ using 1
  ring

theorem sincBarrier : 1/(2*π) < sinc (2.64:ℝ) := by
  have hp := pi_gt_d2
  have hq := pi_lt_d4
  have ha : 0.5 ≤ π-2.64 := by linarith
  have hb : π-2.64 ≤ 0.51 := by linarith
  have ht := cubicSin (show 0 ≤ π-2.64 by linarith)
  rw [sin_pi_sub] at ht
  have hc := pow_le_pow_left₀ (by linarith) hb 3
  have hl : (0.47:ℝ) ≤ sin 2.64 := by linarith
  rw [sinc_of_ne_zero (by norm_num : (2.64:ℝ) ≠ 0)]
  calc
    _ < (0.47:ℝ) / 2.64 := by
      have := pi_pos
      field_simp
      <;> linarith
    _ ≤ _ := by gcongr

theorem sincRight {x : ℝ} (hx : π ≤ x) : sinc x ≤ 1/(2*π) := by
  have hp := pi_pos
  have h : 0 < x := hp.trans_le hx
  by_cases k : x ≤ 2*π
  · have h₁ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx) (by linarith : x-π ≤ π)
    rw [sin_sub_pi] at h₁
    rw [sinc_of_ne_zero h.ne']
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le) (by positivity)
  have h₂ := sinc_le_inv_abs h.ne'
  rw [abs_of_pos h, ← one_div] at h₂
  exact le_trans h₂ (one_div_le_one_div_of_le (by positivity) (le_of_not_ge k))

theorem sincDrift {ν b y : ℝ} (hn : 0 ≤ ν) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hs : ν*b ≤ 2.64) :
    (y-b) * (sinc (ν*y) - sinc (ν*b)) ≤ 0 := by
  have h : (2.64:ℝ) ≤ π := by linarith [pi_gt_d2]
  rcases le_total y b with h₁ | h₁
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
      (sub_nonneg.mpr (sincAnti (mul_nonneg hn hy)
        (mul_le_mul_of_nonneg_left h₁ hn) (hs.trans h)))
  refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) (sub_nonpos.mpr ?_)
  rcases le_total (ν*y) π with k | k
  · exact sincAnti (mul_nonneg hn hb) (mul_le_mul_of_nonneg_left h₁ hn) k
  exact le_trans (sincRight k) (sincBarrier.le.trans (sincAnti (mul_nonneg hn hb) hs h))

#print axioms sincLower
#print axioms sincDrift
end BrownianSpan
