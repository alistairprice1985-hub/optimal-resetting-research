import SemigroupCondition

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}
open ProbabilityTheory
variable {Q:ℝ→(X→ℝ)→X→ℝ} {K:ℝ→Kernel X X} {a x:X} {s t u h v:ℝ}
variable {μ ν:ProbabilityMeasure (Records X)} {G D:Finset ℝ} {F:Records X→ℝ}

open scoped Classical
variable {S:ℝ→ℝ}

variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω} {Y:ℝ→Ω→X}

/-- The conditional transition identity for arbitrary Borel events,
    against every event in the natural history through time s. -/
def Markov (π:Measure Ω) (Y:ℝ→Ω→X) (K:ℝ→Kernel X X) :=
  ∀ s t:ℝ,0≤s → s≤t → ∀ E:Set Ω, MeasurableSet[past Y s] E →
    ∀ D:Set X, MeasurableSet D → π (E ∩ Y t ⁻¹' D) = ∫⁻ ω in E,K (t-s) (Y s ω) D ∂π

theorem Tested.markov [IsFiniteMeasure π] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t:ℝ,Measurable (Y t)) : Markov π Y K := by
  intro s t l k E e D d
  let R:=π.restrict E
  let M:Kernel Ω X:=(K (t-s)).comap (Y s) (m s)
  let N:Kernel Unit Ω:=Kernel.const Unit R
  have b:=sub_nonneg.mpr k
  letI: IsMarkovKernel (K (t-s)):=(p.measures _ b).toIsMarkovKernel
  letI: IsMarkovKernel M:=by unfold M;infer_instance
  letI: IsFiniteKernel N:=by unfold N R;infer_instance
  have w:R.map (Y t)=(M ∘ₖ N) ():=by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have i:Integrable (⇑f) ((M ∘ₖ N) ()):=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_map (m _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      Kernel.integral_comp i]
    change (∫ ω in E,f (Y t ω) ∂π)=∫ ω in E, ∫ y,f y ∂K (t-s) (Y s ω) ∂π
    simp_rw [(p.measures _ b).integral _ _ f.continuous]
    exact j.history p m l k e f.continuous
  have r:=congrArg (fun ν:Measure X=>ν D) w
  change R.map (Y t) D=(M ∘ₖ N) () D at r
  rw [Measure.map_apply (m _) d,Kernel.comp_apply' _ _ _ d] at r
  unfold R at r
  rw [Measure.restrict_apply ((m _) d),Set.inter_comm] at r
  exact r

#print axioms Tested.markov

end RealRestart.Transition

