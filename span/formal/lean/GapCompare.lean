import GapCrossing
import GapRaw

/-! Strict comparisons of the two extreme trial quotients at each site. -/
noncomputable section
open Real Polynomial Set Filter MeasureTheory
namespace BrownianSpan

theorem sourceContinuous (Q : ℝ[X]) : Continuous (source Q) := by
  rw [show source Q = segmentKernel 1 Q by ext t; rw [source,segmentKernel,neg_one_mul]]
  exact segmentContinuous _ _

theorem truncContinuous (a : ℝ) (Q : ℝ[X]) : Continuous (truncIntegrand a Q) :=
  (continuous_id.min continuous_const).mul (sourceContinuous Q)

theorem rawIntegral (Q : ℝ[X]) :
    unweighted.raw Q = ∫ t in Ioi 0, source Q t := by
  simp only [Kernel.raw, LinearMap.coe_mk,AddHom.coe_mk, Kernel.integrand,
    unweighted,one_mul]

theorem compareUpper {P : ℝ[X]} {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : P ≠ 0)
    (ortho : unweighted.raw ((X-C v)*P^2) = 0) :
    0 < truncatedWeight a ((X-C v)*P^2) := by
  let Q := (X-C v)*P^2
  have eq (t : ℝ) : truncIntegrand a Q t - min v a * source Q t =
      ((min t a - min v a)*(t-v)) * (exp (-t)*eval t P ^ 2) := by
    simp only [truncIntegrand,Q,source,eval_mul,eval_sub,eval_pow,eval_C,eval_X]
    ring
  have h : min v a * unweighted.raw Q < truncatedWeight a Q := by
    rw [truncIntegral ha,rawIntegral,←integral_const_mul]
    apply strictIntegral (continuous_const.mul (sourceContinuous Q)) (truncContinuous _ _)
      ((sourceInt Q).const_mul _) (truncInt ha Q)
    · intro t _
      simp only [Pi.mul_apply]
      rw [←sub_nonneg,eq]
      exact mul_nonneg (rising _ _ _) (mul_nonneg (exp_pos _).le (sq_nonneg _))
    · obtain ⟨t,ht,nz⟩ := nonzeroIn hp (Ioo_infinite (lt_min hv ha))
      refine ⟨t,ht.1,?_⟩
      simp only [Pi.mul_apply]
      rw [←sub_pos,eq]
      exact mul_pos (risingStrict ht.2) (mul_pos (exp_pos _) (sq_pos_of_ne_zero nz))
  rw [show unweighted.raw Q = 0 from ortho,mul_zero] at h
  exact h

theorem compareLower {P : ℝ[X]} {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hp : P ≠ 0)
    (ortho : unweighted.w ((X-C u)*P^2) = 0) :
    truncatedWeight a ((X-C u)*P^2) < 0 := by
  let Q := (X-C u)*P^2
  have eq (t : ℝ) : min u a * source (X*Q) t - u * truncIntegrand a Q t =
      ((t*min u a - u*min t a)*(t-u)) * (exp (-t)*eval t P ^ 2) := by
    simp only [truncIntegrand,Q,source,eval_mul,eval_sub,eval_pow,eval_C,eval_X]
    ring
  have h : u*truncatedWeight a Q < min u a * unweighted.w Q := by
    rw [truncIntegral ha,Kernel.w_eq,rawIntegral,←integral_const_mul,←integral_const_mul]
    apply strictIntegral (continuous_const.mul (truncContinuous _ _))
      (continuous_const.mul (sourceContinuous _)) ((truncInt ha Q).const_mul _)
      ((sourceInt _).const_mul _)
    · intro t ht
      simp only [Pi.mul_apply]
      rw [←sub_nonneg,eq]
      exact mul_nonneg (falling ha hu ht) (mul_nonneg (exp_pos _).le (sq_nonneg _))
    · obtain ⟨t,ht,nz⟩ := nonzeroIn hp (Ioi_infinite (max u a))
      have lt : max u a < t := ht
      refine ⟨t,hu.trans ((max_lt_iff.mp lt).1),?_⟩
      simp only [Pi.mul_apply]
      rw [←sub_pos,eq]
      exact mul_pos (fallingStrict ha hu lt) (mul_pos (exp_pos _) (sq_pos_of_ne_zero nz))
  rw [show unweighted.w Q = 0 from ortho,mul_zero] at h
  exact neg_of_mul_neg_right h hu.le

#print axioms compareUpper
#print axioms compareLower
end BrownianSpan

