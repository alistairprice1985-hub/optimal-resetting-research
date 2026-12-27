import SemigroupRestartTransform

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

theorem HasTail.equalMap (l:HasTail π τ S) (v:HasTail ν σ S) :
    π.map τ=ν.map σ := by
  letI:=Measure.isProbabilityMeasure_map (μ:=π) l.measurable.aemeasurable
  letI:=Measure.isProbabilityMeasure_map (μ:=ν) v.measurable.aemeasurable
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real,cdf_eq_real,←compl_Ioi,measureReal_compl measurableSet_Ioi,
    measureReal_compl measurableSet_Ioi,probReal_univ,probReal_univ,
    map_measureReal_apply l.measurable measurableSet_Ioi,
    map_measureReal_apply v.measurable measurableSet_Ioi]
  by_cases h:0≤t
  · change 1-π.real {ω|t<τ ω}=1-ν.real {η|t<σ η}
    rw [l.mass _ h,v.mass _ h]
  have a:τ ⁻¹' Ioi t=univ:=eq_univ_of_forall (fun ω=>(not_le.mp h).trans_le (l.nonneg ω))
  have b:σ ⁻¹' Ioi t=univ:=eq_univ_of_forall (fun ω=>(not_le.mp h).trans_le (v.nonneg ω))
  rw [a,b,probReal_univ,probReal_univ]

theorem HasTail.equalIntegral (l:HasTail π τ S) (v:HasTail ν σ S)
    {f:ℝ→ℝ} (c:Measurable f) : (∫ ω,f (τ ω) ∂π)=(∫ η,f (σ η) ∂ν) := by
  rw [←integral_map l.measurable.aemeasurable c.aestronglyMeasurable,l.equalMap v,
    integral_map v.measurable.aemeasurable c.aestronglyMeasurable]

theorem HasTail.transferIntegral (l:HasTail π τ S) (v:HasTail ν σ S)
    {f:ℝ→ℝ} (c:Measurable f) (k:Integrable (fun ω=>f (τ ω)) π) :
    Integrable (fun η=>f (σ η)) ν := by
  change Integrable (f ∘ σ) ν
  rw [←integrable_map_measure c.aestronglyMeasurable v.measurable.aemeasurable,←l.equalMap v,
    integrable_map_measure c.aestronglyMeasurable l.measurable.aemeasurable]
  exact k

#print axioms HasTail.transferIntegral

end RealRestart.Transition

