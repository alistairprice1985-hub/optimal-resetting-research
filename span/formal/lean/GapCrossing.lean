import GapTruncated

/-! Pointwise strict covariance tests for min(t,a) and min(t,a)/t. -/
noncomputable section
open Real Polynomial Set Filter MeasureTheory
namespace BrownianSpan

theorem strictIntegral {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (lf : IntegrableOn f (Ioi 0)) (lg : IntegrableOn g (Ioi 0))
    (le : ∀ t, 0 < t → f t ≤ g t)
    (lt : ∃ t : ℝ, 0 < t ∧ f t < g t) :
    (∫ t in Ioi 0, f t) < ∫ t in Ioi 0, g t := by
  rw [←sub_pos,←integral_sub lg lf]
  have pos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ g t - f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (le t ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae pos (lg.sub lf)).mpr
  have op : IsOpen (Function.support (fun t => g t - f t) ∩ Ioi 0) :=
    (isOpen_ne_fun (cg.sub cf) continuous_const).inter isOpen_Ioi
  obtain ⟨t,ht,h⟩ := lt
  exact op.measure_pos volume ⟨t,(sub_pos.mpr h).ne',ht⟩

theorem rising (a v t : ℝ) : 0 ≤ (min t a - min v a)*(t-v) := by
  rcases le_total v t with h|h
  · exact mul_nonneg (sub_nonneg.mpr (min_le_min_right a h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (min_le_min_right a h))
      (sub_nonpos.mpr h)

theorem risingStrict {a v t : ℝ} (h : t < min v a) :
    0 < (min t a - min v a)*(t-v) := by
  rw [min_eq_left (h.trans_le (min_le_right _ _)).le]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
    (sub_neg.mpr (h.trans_le (min_le_left _ _)))

theorem crossProduct {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (h : u ≤ t) :
    u*min t a ≤ t*min u a := by
  rcases le_total u a with j|j
  · rw [min_eq_left j,mul_comm t]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le
  · rw [min_eq_right j,min_eq_right (j.trans h)]
    exact mul_le_mul_of_nonneg_right h ha.le

theorem falling {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (ht : 0 < t) :
    0 ≤ (t*min u a - u*min t a)*(t-u) := by
  rcases le_total u t with h|h
  · exact mul_nonneg (sub_nonneg.mpr (crossProduct ha hu h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (crossProduct ha ht h))
      (sub_nonpos.mpr h)

theorem fallingStrict {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (h : max u a < t) :
    0 < (t*min u a - u*min t a)*(t-u) := by
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp h
  apply mul_pos _ (sub_pos.mpr ht)
  rw [min_eq_right ht'.le]
  rcases le_total u a with j|j
  · rw [min_eq_left j,mul_comm t]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left ht' hu)
  · rw [min_eq_right j]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right ht ha)

theorem nonzeroIn {P : ℝ[X]} (hp : P ≠ 0) {s : Set ℝ} (hs : s.Infinite) :
    ∃ t ∈ s, eval t P ≠ 0 := by
  classical
  obtain ⟨t,ht,h⟩ := hs.exists_notMem_finset P.roots.toFinset
  exact ⟨t,ht,fun e => h (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))⟩

#print axioms strictIntegral
#print axioms fallingStrict
end BrownianSpan

