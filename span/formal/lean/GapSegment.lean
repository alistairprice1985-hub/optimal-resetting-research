import GapLayout
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Differentiation under a bounded Laplace integral. Multiplying the Brownian
mean-time gap by q times the success probability produces a compactly
supported integral with first-order point terms at the reset sites.
-/
noncomputable section
open Real Polynomial MeasureTheory Set Filter Topology
namespace BrownianSpan

def segmentKernel (q : ℝ) (P : ℝ[X]) (t : ℝ) := exp (-q*t)*eval t P

theorem segmentContinuous (q : ℝ) (P : ℝ[X]) : Continuous (segmentKernel q P) :=
  (continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_iff_continuousAt.mpr fun t => (P.hasDerivAt t).continuousAt)

theorem segmentInt (a q : ℝ) (P : ℝ[X]) :
    IntegrableOn (segmentKernel q P) (Ioc 0 a) :=
  (segmentContinuous q P).integrableOn_Icc.mono_set Ioc_subset_Icc_self

def segment (a q : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ t in Ioc 0 a, segmentKernel q P t
  map_add' P Q := by
    rw [← integral_add (segmentInt a q P) (segmentInt a q Q)]
    simp only [segmentKernel,eval_add,mul_add]
  map_smul' c P := by
    simp only [RingHom.id_apply, smul_eq_mul, smul_eq_C_mul, segmentKernel, eval_C_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by ring)

theorem segmentDiff (a q : ℝ) (P : ℝ[X]) :
    HasDerivAt (fun z => segment a z P) (-segment a q (X*P)) q := by
  let F := fun z t : ℝ => segmentKernel z P t
  let D := fun z t : ℝ => -segmentKernel z (X*P) t
  let B := fun t : ℝ => ‖D (q-1) t‖
  let μ := volume.restrict (Ioc 0 a)
  have h₀ : Ioi (q-1) ∈ 𝓝 q := Ioi_mem_nhds (by linarith)
  have h₁ : ∀ᶠ z in 𝓝 q, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall (fun z => (segmentInt a z P).aestronglyMeasurable)
  have h₂ : Integrable (F q) μ := segmentInt a q P
  have h₃ : AEStronglyMeasurable (D q) μ :=
    ((segmentInt a q (X*P)).neg).aestronglyMeasurable
  have h₄ : ∀ᵐ t ∂μ, ∀ z ∈ Ioi (q-1), ‖D z t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    simp only [D,B,segmentKernel,norm_neg,norm_mul,Real.norm_eq_abs,abs_exp]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hz)) ht.1.le))
      (abs_nonneg _)
  have h₅ : Integrable B μ := ((segmentInt a (q-1) (X*P)).neg).norm
  have h₆ : ∀ᵐ t ∂μ, ∀ z ∈ Ioi (q-1), HasDerivAt (fun y => F y t) (D z t) z := by
    refine Eventually.of_forall (fun t z _ => ?_)
    convert (((hasDerivAt_id' z).neg.mul_const t).exp.mul_const (eval t P)) using 1
    simp only [D,segmentKernel,eval_mul,eval_X,Pi.neg_apply]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le h₀ h₁ h₂ h₃ h₄ h₅ h₆).2
  simp only [D,integral_neg] at h
  exact h

#print axioms segmentDiff
end BrownianSpan

