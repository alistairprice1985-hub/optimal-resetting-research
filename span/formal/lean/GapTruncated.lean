import GapTheorem

/-!
The potential measure of one site, with weight min(t,a) exp(−t). Its
integration-by-parts formula identifies flat contact with exact quadrature.
-/
noncomputable section
open Real Polynomial MeasureTheory Set Filter
namespace BrownianSpan

def truncatedWeight (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (segment a 1).comp (LinearMap.mul ℝ ℝ[X] X) + a • (unweighted.raw - segment a 1)

theorem truncFormula (a : ℝ) (P : ℝ[X]) :
    truncatedWeight a P = segment a 1 (X*P) + a*(unweighted.raw P - segment a 1 P) := rfl

def truncIntegrand (a : ℝ) (P : ℝ[X]) (t : ℝ) := min t a * source P t

theorem truncInt {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    IntegrableOn (truncIntegrand a P) (Ioi 0) := by
  have h : Continuous (fun t : ℝ => min t a) := continuous_id.min continuous_const
  apply Integrable.bdd_mul (sourceInt P) h.aestronglyMeasurable (c:=a)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (lt_min ht ha)]
  exact min_le_right _ _

theorem splitIntegral {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi 0, f t) = (∫ t in Ioc 0 a, f t) + ∫ t in Ioi a, f t := by
  have d : Disjoint (Ioc 0 a) (Ioi a) :=
    disjoint_left.mpr (fun t h h' => not_lt.mpr h.2 h')
  rw [←Ioc_union_Ioi_eq_Ioi ha.le]
  exact setIntegral_union d measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self)
    (hf.mono_set (Ioi_subset_Ioi ha.le))

theorem truncIntegral {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    truncatedWeight a P = ∫ t in Ioi 0, truncIntegrand a P t := by
  have e : unweighted.raw P = segment a 1 P + ∫ t in Ioi a, source P t := by
    simp only [Kernel.raw, LinearMap.coe_mk,AddHom.coe_mk, Kernel.integrand,
      unweighted,one_mul,segment,segmentKernel,neg_one_mul]
    exact splitIntegral ha (sourceInt P)
  rw [truncFormula,e,add_sub_cancel_left,splitIntegral ha (truncInt ha P),←integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [segmentKernel,neg_one_mul,eval_mul,eval_X,truncIntegrand,
      min_eq_left ht.2,source]
    ring
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [truncIntegrand,min_eq_right (le_of_lt ht)]

theorem segmentIBP {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    segment a 1 (derivative P-P) = exp (-a)*eval a P - eval 0 P := by
  change (∫ t in Ioc 0 a, segmentKernel 1 (derivative P-P) t) = _
  have h (t : ℝ) : HasDerivAt (source P) (segmentKernel 1 (derivative P-P) t) t := by
    rw [segmentKernel,neg_one_mul]
    exact sourceDerivative P t
  rw [←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) ((segmentContinuous _ _).intervalIntegrable _ _)]
  simp [source]

theorem truncIBP {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    truncatedWeight a (derivative P-P) = -segment a 1 P := by
  have h := segmentIBP ha (X*P)
  rw [derivative_mul,derivative_X,one_mul, map_sub,map_add,eval_mul,eval_mul,
    eval_X,eval_X,zero_mul,sub_zero] at h
  rw [truncFormula,rawDerivative,segmentIBP ha,mul_sub,map_sub]
  linarith only [h]

#print axioms truncIntegral
#print axioms truncIBP
end BrownianSpan

