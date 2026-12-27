import SemigroupClockCost
import SemigroupRegeneration

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology ProbabilityTheory
open scoped Classical
variable {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
variable {π:Measure Ω} [IsProbabilityMeasure π] {ν:Measure Λ} [IsProbabilityMeasure ν]
variable {Z:ℝ→Ω→X} {Y:ℝ→Λ→X} {τ:Ω→ℝ} {σ:Λ→ℝ}
variable {K H:ℝ→Kernel X X} {Q R:ℝ→(X→ℝ)→X→ℝ} {q:ℝ→X→ℝ}
variable {r b s t u v z:ℝ} {a o x:X} {G:Finset ℝ} {F:Records X→ℝ}
variable {S T:ℝ→ℝ}

/-- Laplace transform of a no-reset first visit. -/
def hittingTransform (π:Measure Ω) (τ:Ω→ℝ) (r:ℝ) :=
  ∫ ω,Real.exp (-r*τ ω) ∂π

theorem hittingIntegrable (i:0<r) (m:Measurable τ) (h:∀ω,0≤τ ω) :
    Integrable (fun ω=>Real.exp (-r*τ ω)) π := by
  apply (integrable_const (μ:=π) (1:ℝ)).mono' ((measurable_const.mul m).exp.aestronglyMeasurable)
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr i.le) (h ω))

theorem successChance (i:0<r) (m:Measurable τ) (h:∀ω,0≤τ ω) :
    failureRate r π τ=1-hittingTransform π τ r := by
  letI:=isProbabilityMeasure_expMeasure i
  letI:=expNoAtoms r
  have k:=failureMeasurable m
  have f:Integrable ((failure τ).indicator (1:ℝ×Ω→ℝ)) ((expMeasure r).prod π):=
    (integrable_const _).indicator k
  have z (ω:Ω):(∫ b,(failure τ).indicator (1:ℝ×Ω→ℝ) (b,ω) ∂expMeasure r)=
      1-Real.exp (-r*τ ω):=by
    rw [←expTail i (h ω),←probReal_univ (μ:=expMeasure r),←measureReal_compl measurableSet_Ioi,
      ←integral_indicator_one measurableSet_Ioi.compl]
    apply integral_congr_ae
    filter_upwards [expPositive i,(expMeasure r).ae_ne (τ ω)] with b p j
    have y:(b,ω)∈failure τ ↔ b∈(Ioi (τ ω))ᶜ:=by
      simp only [failure,mem_setOf_eq,ringTime,if_pos p,mem_compl_iff,mem_Ioi]
      grind
    simp only [Set.indicator,y,Pi.one_apply]
  have w: (∫ ω,(1:ℝ) ∂π)=1:=by simp
  rw [failureRate,←integral_indicator_one k,integral_prod_symm _ f]
  simp_rw [z]
  rw [integral_sub (integrable_const _) (hittingIntegrable i m h),w]
  rfl

theorem splicePayoff (i:0<r) (h:∀ω,0≤τ ω) (y:Integrable σ ν) (ω:Ω) :
    r*(∫ b,∫ η,spliceTime τ σ (b,ω,η) ∂ν ∂expMeasure r)=
      (1+r*(∫ η,σ η ∂ν))*(1-Real.exp (-r*τ ω)) := by
  rw [←clockCost i (h ω)]
  apply congrArg (fun c=>r*c)
  apply integral_congr_ae
  filter_upwards with b
  by_cases k:ringTime b<τ ω
  · simp only [spliceTime,if_pos k]
    rw [integral_add (integrable_const _) y,integral_const,probReal_univ,one_smul]
  simp [spliceTime,k]

theorem spliceExpectation (i:0<r) (m:Measurable τ) (h:∀ω,0≤τ ω)
    (y:Integrable σ ν) (f:Integrable (spliceTime τ σ) (trial r π ν)) :
    r*(∫ z,spliceTime τ σ z ∂trial r π ν)=
      (1+r*(∫ η,σ η ∂ν))*(1-hittingTransform π τ r) := by
  letI:=isProbabilityMeasure_expMeasure i
  let F (b:ℝ) (ω:Ω):=∫ η,spliceTime τ σ (b,ω,η) ∂ν
  have d:=measurePreserving_prodAssoc (expMeasure r) π ν
  have u:Integrable (Function.uncurry F) ((expMeasure r).prod π):=
    (d.integrable_comp_of_integrable f).integral_prod_left
  have z (ω:Ω):r*(∫ b,F b ω ∂expMeasure r)=
      (1+r*(∫ η,σ η ∂ν))*(1-Real.exp (-r*τ ω)):=splicePayoff i h y _
  have a₀:(∫ z,spliceTime τ σ z ∂trial r π ν)=∫ b,∫ ω,F b ω ∂π ∂expMeasure r:=by
    exact (d.integral_comp' (spliceTime τ σ)).symm.trans
      ((integral_prod _ (d.integrable_comp_of_integrable f)).trans (integral_integral u).symm)
  rw [a₀,integral_integral_swap u,←integral_const_mul]
  simp_rw [z]
  rw [integral_const_mul,integral_sub (integrable_const _) (hittingIntegrable i m h),
    integral_const,probReal_univ,one_smul]
  rfl

#print axioms successChance
#print axioms spliceExpectation

end RealRestart.Transition

