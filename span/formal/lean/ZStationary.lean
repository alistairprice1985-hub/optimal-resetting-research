import ZMoments

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

variable {s : Finset ℝ} {p : ℝ → ℝ} {q l M B : ℝ}

theorem Law.tiltedBound (u : Law s p) (q M : ℝ) :
    (1-M)*F s p q + q*moment s p 1 q ≤ exp (-M) := by
  calc
    _ = ∑ i ∈ s, (p i * exp (-i*q)) * (i*q-M+1) := by
      simp only [F,lap,id,moment, pow_one, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (by intro _ _; ring)
    _ ≤ ∑ i ∈ s, p i*exp (-M) := by
      apply sum_le_sum
      intro i hi
      have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (i*q-M))
                (mul_pos (u.prob i hi) (exp_pos (-i*q))).le
      rwa [mul_assoc _ _ (exp (i*q-M)),← Real.exp_add,show -i*q+(i*q-M) = -M by ring] at v
    _ = exp (-M) := by rw [← sum_mul,u.total,one_mul]

theorem tiltedExpLower (h : 0 < M) (v : 1-M/2 ≤ exp (-M)) : 3/2 < M := by
  by_contra! k
  have up := mul_le_mul_of_nonneg_right v (exp_pos M).le
  rw [← exp_add, neg_add_cancel, exp_zero] at up
  have a := mul_le_mul_of_nonneg_left (cubicExp h.le) (by linarith : 0 ≤ 1-M/2)
  have b : M^2 ≤ 9/4 := by nlinarith
  have c : M^3 ≤ 27/8 := by nlinarith [mul_le_mul_of_nonneg_right b h.le]
  linarith only [up,a,mul_pos h (by linarith : 0 < 6-M^2-M^3)]

theorem stationEq (hl : 0 < l) (e : Van (miss l (F s p)) q 1) :
    q*moment s p 1 q = 2*(1-F s p q)*F s p q := by
  have H := e.base
  unfold miss at H
  have v := e.first (le_refl _)
  rw [miss_first] at v
  apply mul_left_cancel₀ (show (l+q^2) ≠ 0 from (by positivity : 0 < l+q^2).ne')
  calc
    _ = q*((l+q^2)*moment s p 1 q) := by ring
    _ = q*(2*q*F s p q) := by rw [← sub_eq_zero.mp v]
    _ = _ := by
      have t : (l+q^2)*(1-F s p q) = q^2 := by linarith only [H]
      linarith only [congrArg (fun y : ℝ => y*F s p q) t]

theorem Law.stationaryLower (u : Law s p) (hq : 0 < q) (hl : 0 < l)
    (e : Van (miss l (F s p)) q 1) :
    3/2 < 2*(1-F s p q) ∧ q*moment s p 1 q = 2*(1-F s p q)*F s p q := by
  have hv := stationEq hl e
  have hp : 0 < 2*(1-F s p q) := by
    have c := mul_pos hq (u.positiveMoment q 1)
    rw [hv] at c
    exact pos_of_mul_pos_left c (u.positiveF q).le
  refine ⟨tiltedExpLower hp ?_,hv⟩
  have H := u.tiltedBound q (2*(1-F s p q))
  rw [hv] at H
  linarith only [H]

theorem Law.maxScaled (u : Law s p) (hq : 0 < q) (hl : 0 < l)
    (e : Van (miss l (F s p)) q 1) (m : ∀ x ∈ s, x ≤ B) : 3/2 < q*B := by
  have v : moment s p 1 q ≤ B * F s p q := by
    simp only [moment,F,lap,pow_one,mul_sum,id]
    apply sum_le_sum
    intro i hi
    rw [mul_comm _ i]
    exact mul_le_mul_of_nonneg_right (m i hi)
      (mul_pos (u.prob i hi) (Real.exp_pos _)).le
  obtain ⟨f,w⟩ := u.stationaryLower hq hl e
  apply lt_of_mul_lt_mul_right _ (u.positiveF q).le
  rw [mul_assoc]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right f (u.positiveF q))
    (w ▸ mul_le_mul_of_nonneg_left v hq.le)

#print axioms Law.maxScaled
end ResetSpanCheck
