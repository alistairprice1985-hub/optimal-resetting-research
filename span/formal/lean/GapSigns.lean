import GapFunctional

/-! Two applications of the mean value theorem, undoing one double root. -/
noncomputable section
open Real Polynomial Set
namespace BrownianSpan
namespace Layout
variable {m : ℕ} (a : Layout m) (ν r : ℝ)

theorem shiftedRise (P : ℝ[X]) {q u : ℝ} (hu : q < u) :
    ∃ t ∈ Ioo q u, exp (r*u)*a.defect ν u P - exp (r*q)*a.defect ν q P =
      exp (r*t)*a.defect ν t ((C r-X)*P)*(u-q) := by
  have c : Continuous (fun z => exp (r*z)*a.defect ν z P) :=
    continuous_iff_continuousAt.mpr (fun z => (a.shiftedDiff ν z P r).continuousAt)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope _ _ hu c.continuousOn
    (fun z _ => a.shiftedDiff ν z P r)
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hu).ne').mp h).symm⟩

theorem undoPair {P : ℝ[X]} (h : a.defect ν 1 P = 0)
    (g : a.defect ν 1 ((C r-X)*P) = 0)
    (pos : ∀ z ≠ 1, 0 < a.defect ν z ((C r-X)*((C r-X)*P)))
    (q : ℝ) (hq : q ≠ 1) : 0 < a.defect ν q P := by
  rcases lt_or_gt_of_ne hq with hq|hq
  · obtain ⟨t,ht,eq⟩ := a.shiftedRise ν r P hq
    obtain ⟨u,hu,fu⟩ := a.shiftedRise ν r ((C r-X)*P) ht.2
    rw [h,mul_zero,zero_sub] at eq
    rw [g,mul_zero,zero_sub] at fu
    have hp := mul_pos (mul_pos (exp_pos (r*u)) (pos u hu.2.ne)) (sub_pos.mpr ht.2)
    rw [←fu] at hp
    have neg := mul_neg_of_neg_of_pos (neg_pos.mp hp) (sub_pos.mpr hq)
    rw [←eq] at neg
    exact pos_of_mul_pos_right (neg_neg_iff_pos.mp neg) (exp_pos _).le
  · obtain ⟨t,ht,eq⟩ := a.shiftedRise ν r P hq
    obtain ⟨u,hu,fu⟩ := a.shiftedRise ν r ((C r-X)*P) ht.1
    rw [h,mul_zero,sub_zero] at eq
    rw [g,mul_zero,sub_zero] at fu
    have hp := mul_pos (mul_pos (exp_pos (r*u)) (pos u hu.1.ne')) (sub_pos.mpr ht.1)
    rw [←fu] at hp
    have gt := mul_pos hp (sub_pos.mpr hq)
    rw [←eq] at gt
    exact pos_of_mul_pos_right gt (exp_pos _).le

#print axioms undoPair
end Layout
end BrownianSpan

