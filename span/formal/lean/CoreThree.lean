import ZCutoff
import CoreTail

/-! Section 7. An explicit scale from the first three tilted moments. -/
noncomputable section
open Finset Real
namespace ResetSpanCheck

variable {s : Finset ℝ} {p : ℝ → ℝ} {ν w B a : ℝ}

theorem expScale : exp 1 / 2 < 34/25 := by
  have d := Real.exp_bound' (show (0:ℝ) ≤ 1 by norm_num) le_rfl (show 0 < (7:ℕ) by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at d
  linarith

private theorem Law.cubicTest (u : Law s p) (bound : ∀ x ∈ s, a ≤ x) (c : ℝ) :
    0 ≤ moment s p 3 1 - (2*c+a)*moment s p 2 1 +
      (c^2+2*c*a)*moment s p 1 1 - a*c^2*F s p 1 := by
  calc
    _ ≤ ∑ i ∈ s, p i * exp (-i*1) * (i-a) * (i-c)^2 := by
      apply sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (mul_pos (u.prob i hi) (exp_pos _)).le
        (sub_nonneg.mpr (bound i hi))) (sq_nonneg _)
    _ = _ := by
      simp only [moment,F,lap,id,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl (by intro _ _; ring)


theorem cubic95 (h : w ≤ 477/500) :
    (48*w^3-24*w^2) - (2*(43/10)+6/5)*(8*w^2-2*w)
      + ((43/10)^2+2*(43/10)*(6/5))*(2*w)-(6/5)*(43/10)^2 < 0 := by
  have pn : 0 ≤ 48*(w^2+(477/500)*w+(477/500)^2) -
      (512/5)*(w+477/500) + 3861/50 := by
    nlinarith only [sq_nonneg (w - (512/5 - 48*(477/500))/96)]
  have c := mul_nonneg (sub_nonneg.mpr h) pn
  nlinarith only [c]

theorem Law.fastScaled (u : Law s p) (hν : 0 < ν) (gν : ν < 47/200)
    (e : Van (miss (ν^2) (F s p)) 1 3) (bound : ∀ i ∈ s, a ≤ i) :
    ν*a < 141/500 := by
  have hl := pow_pos hν 2
  rcases le_or_gt ν (11/50) with low | high
  · obtain ⟨x,hx,hh⟩ := u.fastBelow hl e
    linarith only [mul_lt_mul_of_pos_left ((bound x hx).trans_lt hh) hν, low]
  have smaller : ∃ i ∈ s, i < 6/5 := by
    by_contra! lower
    let w := 1-F s p 1
    have z := e.base
    unfold miss at z
    have h : w*(ν^2+1)=1 := by dsimp only [w]; linarith only [z]
    have t : w ≤ 477/500 := by
      apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
      rw [h]
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/50) high.le 2]
    have hh := u.cubicTest lower (43/10)
    obtain ⟨m1,m2,m3⟩ := fast3 hl e (rfl : w = _)
    rw [m1,m2,m3] at hh
    linarith only [hh,mul_neg_of_neg_of_pos (cubic95 t) (u.positiveF 1)]
  obtain ⟨x,hx,hh⟩ := smaller
  linarith only [mul_lt_mul_of_pos_left ((bound x hx).trans_lt hh) hν, gν]

theorem Law.thirdRows (u : Law s p) (hν : 0 < ν) (gν : ν < 47/200)
    (e : Van (miss (ν^2) (F s p)) 1 3) (ap : 0 < a)
    (bound : ∀ i ∈ s, a ≤ i) (cap : B ≤ 41/5*a) :
    ∃ k, exp 1 * ν / 2 ≤ k ∧ CoreTail.Rows (k*B) (k*a) := by
  have h := u.fastScaled hν gν e bound
  refine ⟨(48/125)/a, ?_, Or.inl ⟨?_, div_mul_cancel₀ _ ap.ne'⟩⟩
  · apply (le_div_iff₀ ap).mpr
    linarith only [mul_lt_mul_of_pos_right expScale (mul_pos hν ap), h]
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ap).mpr
    linarith

theorem Law.thirdCDF (u : Law s p) (hν : 0 < ν) (gν : ν < 47/200)
    (e : Van (miss (ν^2) (F s p)) 1 3) (ap : 0 < a)
    (bound : ∀ i ∈ s, a ≤ i) (cap : B ≤ 41/5*a) (top : ∀ i ∈ s, i ≤ B)
    (optimal : ∀ q : ℝ, 0 < q → miss (ν^2) (F s p) q ≤ 0) : CoreTail.CDF s p a := by
  obtain ⟨k,hk,rows⟩ := u.thirdRows hν gν e ap bound cap
  exact CoreTail.rowsCDF u ap top hν optimal hk rows

#print axioms Law.thirdCDF
end ResetSpanCheck
