import SemigroupStopTests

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

variable {σ:Ω→ℝ} {E:Set Ω} {h:ℝ}

/-- Conditional transitions at arbitrary finite nonnegative stopping times
    for the natural (uncompleted) history. -/
def StrongMarkov (π:Measure Ω) (Y:ℝ→Ω→X) (K:ℝ→Kernel X X) :=
  ∀σ:Ω→ℝ,Stopping Y σ → ∀t:ℝ,0≤t →
    Measurable (fun ω=>Y (σ ω+t) ω) ∧ ∀E:Set Ω,Known Y σ E →
    ∀D:Set X,MeasurableSet D →
      π (E ∩ {ω|Y (σ ω+t) ω∈D})=∫⁻ ω in E,K t (Y (σ ω) ω) D ∂π

theorem RegularProcess.strongMarkov (g:RegularProcess π Y τ Q K a x S z) (p:Kernels Q K a) :
    StrongMarkov π Y K := by
  intro σ v t i
  have m:=g.coordinates
  have c:=g.regular
  have u:=v.afterMeasurable m c i
  have y:=v.afterMeasurable m c le_rfl
  refine ⟨u,?_⟩
  intro E d D e
  let R:=π.restrict E
  let M:Kernel Ω X:=(K t).comap (afterStop Y σ 0) y
  let N:Kernel Unit Ω:=Kernel.const Unit R
  letI: IsMarkovKernel (K t):=(p.measures _ i).toIsMarkovKernel
  letI: IsMarkovKernel M:=by unfold M;infer_instance
  letI: IsFiniteKernel N:=by unfold N R;infer_instance
  have w:R.map (afterStop Y σ t)=(M ∘ₖ N) ():=by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have b:Integrable (⇑f) ((M ∘ₖ N) ()):=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_map u.aemeasurable f.continuous.measurable.aestronglyMeasurable,Kernel.integral_comp b]
    change (∫ ω in E,f (afterStop Y σ t ω) ∂π)=∫ ω in E, ∫ y,f y ∂K t (afterStop Y σ 0 ω) ∂π
    simp_rw [(p.measures _ i).integral _ _ f.continuous]
    exact g.tests.stopLaw p m c v d i f.continuous
  have r:=congrArg (fun ν:Measure X=>ν D) w
  change R.map (afterStop Y σ t) D=(M ∘ₖ N) () D at r
  rw [Measure.map_apply u e,Kernel.comp_apply' _ _ _ e] at r
  unfold R at r
  rw [Measure.restrict_apply (u e),Set.inter_comm] at r
  change π (E ∩ {ω|Y (σ ω+t) ω∈D})=∫⁻ ω in E,K t (afterStop Y σ 0 ω) D ∂π at r
  simpa only [afterStop,add_zero] using r

#print axioms RegularProcess.strongMarkov

end RealRestart.Transition

