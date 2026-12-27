import ZFast

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

variable {s : Finset ℝ} {p : ℝ → ℝ} {l w B a q t : ℝ}

private theorem cubicSign (h : 3/4 < w) (g : w < 1) :
   (48*w^3-24*w^2)-(2*(19/4)+127/100)*(8*w^2-2*w)
      + ((19/4)^2+2*(19/4)*(127/100))*(2*w)-(127/100)*(19/4)^2 < 0 := by
  have wp : 0 < w := by linarith
  have p := mul_pos (show 0 < 1-w by linarith)
    (show 0 < 48*(w-13/20)^2+(6/25)*w+1671/200 by positivity)
  linarith only [p]

private theorem Law.test (u : Law s p) (bound : ∀ x ∈ s, a ≤ x) (c : ℝ) :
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

theorem Law.fastBelow (u : Law s p) (hl : 0 < l)
    (e : Van (miss l (F s p)) 1 3) : ∃ i ∈ s, i < 127/100 := by
  by_contra! lower
  let w := 1-F s p 1
  have f := u.positiveF 1
  have g := (u.stationaryLower (show (0:ℝ)<1 by norm_num) hl
    (show Van (miss l (F s p)) 1 1 by intro j hj; exact e j (by omega))).1
  have v := cubicSign (show 3/4 < w by dsimp only [w]; linarith)
    (show w < 1 by dsimp only [w]; linarith)
  have h := u.test lower (19/4)
  obtain ⟨m1,m2,m3⟩ := fast3 hl e (rfl : w = _)
  rw [m1,m2,m3] at h
  linarith only [h,mul_neg_of_neg_of_pos v f]

/-- A slow double/fast quadruple or stronger pair of contacts under the
    incumbent bound has t=1-qSlow/qFast strictly below the verified cutoff. -/
theorem Law.cutoff (u : Law s p) (hl : 0 < l) (hq : 0 < 1-t)
    (fast : Van (miss l (F s p)) 1 3) (slow : Van (miss l (F s p)) (1-t) 1)
    (cap : ∀ i ∈ s, ∀ j ∈ s, j ≤ (8062/1000)*i) :
    t < 854/1000 ∧ t < 7/8 := by
  obtain ⟨x,hx,h⟩ := u.fastBelow hl fast
  have v := u.maxScaled hq hl slow (cap x hx)
  have b : 3/2 < (1-t)*(8062/1000*(127/100)) := v.trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (by norm_num)) hq)
  constructor <;> linarith only [b]

#print axioms Law.fastBelow
#print axioms Law.cutoff
end ResetSpanCheck
