import CoreTailBase

/-! The global Laplace bound implies the cumulative bound, using only a
one-variable polynomial comparison in the large-span case. -/
noncomputable section
open Finset Real
namespace ResetSpanCheck.CoreTail
variable {s : Finset ℝ} {p : ℝ → ℝ} {a B x ν k : ℝ}

theorem laplaceLower (u : Law s p) (xp : 0 < x) :
    cdf s p x * exp (-2) ≤ F s p (2 / x) := by
  unfold cdf F lap
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases e : i ≤ x
  · simp only [if_pos e, id]
    apply mul_le_mul_of_nonneg_left _ (u.prob i hi).le
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc, le_div_iff₀ xp]
    linarith only [e]
  · simp only [if_neg e, zero_mul]
    exact (mul_pos (u.prob i hi) (exp_pos _)).le

theorem sqrtBound (u : Law s p) (xp : 0 < x) (np : 0 < ν)
    (optimal : ∀ q : ℝ, 0 < q → miss (ν^2) (F s p) q ≤ 0)
    (scale : exp 1 * ν / 2 ≤ k) : √(cdf s p x) ≤ k*x := by
  have low := laplaceLower u xp
  have hF := (mul_nonneg (cdfBounds u x).1 (exp_pos (-2)).le).trans low
  have top := optimal (2/x) (by positivity)
  unfold miss at top
  have h : (2/x)^2 * F s p (2/x) ≤ ν^2 := by
    linarith only [top,mul_nonneg (sq_nonneg ν) hF]
  have hx : x^2 * (2/x)^2 = 4 := by field_simp; ring
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg x)
  rw [← mul_assoc, hx] at h'
  have hv : cdf s p x * exp (-2) * 4 ≤ x^2 * ν^2 := by linarith only [h',low]
  have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg (exp 1))
  have he : exp 1 ^2 * exp (-2) = 1 := by
    rw [sq, ← exp_add, ← exp_add, show (1:ℝ)+1+ -2 = 0 by ring, exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right scale xp.le)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  linarith only [hh, congrArg (fun y => y * cdf s p x) he]

/-- The quintic comparison in the square root variable. -/
def Pointwise (b c : ℝ) : Prop :=
  ∀ (z y : ℝ), 0 ≤ z → z ≤ 1 → z ≤ y → c ≤ y →
    b*z^2*(1-z^2) + (1-z^2/2)*c ≤ (2-z^4)*y

theorem scaledCDF (u : Law s p) (ap : 0 < a) (top : ∀ i ∈ s, i ≤ B)
    (np : 0 < ν) (optimal : ∀ q : ℝ, 0 < q → miss (ν^2) (F s p) q ≤ 0)
    (scale : exp 1 * ν / 2 ≤ k) (quintic : Pointwise (k*B) (k*a)) :
    CDF s p a := by
  apply cdfOfSegment u ap top
  intro x ax _
  have kp : 0 < k := lt_of_lt_of_le (by positivity) scale
  have hp := (cdfBounds u x).1
  have hz : √(cdf s p x) ≤ 1 := by simpa using Real.sqrt_le_sqrt (cdfBounds u x).2
  have w := quintic _ _ (Real.sqrt_nonneg _) hz
    (sqrtBound u (ap.trans_le ax) np optimal scale) (mul_le_mul_of_nonneg_left ax kp.le)
  rw [show (√(cdf s p x))^4 = ((√(cdf s p x))^2)^2 by ring, Real.sq_sqrt hp] at w
  apply le_of_mul_le_mul_left _ kp
  linarith only [w]

/-- The two-site bound, allowing equality at B = 37a/10. -/
theorem smallCDF (u : Law s p) (ap : 0 < a) (top : ∀ i ∈ s, i ≤ B)
    (span : 10*B ≤ 37*a) : CDF s p a := by
  apply cdfOfSegment u ap top
  intro x ax _
  have hp := (cdfBounds u x).1
  have hm := (cdfBounds u x).2
  let P := cdf s p x
  have q : 0 ≤ 2-P^2 := by dsimp [P]; nlinarith
  have e := mul_le_mul_of_nonneg_right ax q
  have r := mul_le_mul_of_nonneg_right span (mul_nonneg hp (sub_nonneg.mpr hm))
  have t := mul_nonneg ap.le (sq_nonneg (27*P-16))
  dsimp [P] at e t
  linarith only [e,r,t,ap]

#print axioms smallCDF
#print axioms scaledCDF
end ResetSpanCheck.CoreTail
