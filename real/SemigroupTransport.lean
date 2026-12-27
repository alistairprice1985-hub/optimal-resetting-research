import SemigroupHistoryPayoff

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

variable {E D:Type} [MeasurableSpace E] [MeasurableSpace D]
variable {μ:Measure E} [IsProbabilityMeasure μ] {ρ:Measure D} [IsProbabilityMeasure ρ]
variable {A:ℝ→E→X} {B:ℝ→D→X} {α:E→ℝ} {β:D→ℝ}
variable {d:E→ℝ×Ω×E} {d':D→ℝ×Ω×D} {k n m:ℕ}

/-- Continuous finite history moments commute with any measure-preserving
    change of experiment, including coordinate projections. -/
theorem Uses.transport (w:Uses G s F) (e:Continuous F) (c:Continuous f)
    {h:D→Ω}
    (m:MeasurePreserving h ρ π) (l:∀t,Measurable (Z t)) (x:X) (t:ℝ) :
    (∫ ω,F (bundle (fun u=>Z u ∘ h) ω)*f (Z t (h ω)) ∂ρ)=
    ∫ ω,F (bundle Z ω)*f (Z t ω) ∂π := by
  have y:Measurable (fun ω=>F (bundle Z ω)*f (Z t ω)):=
    (w.measurable e l x).mul (c.measurable.comp (l t))
  rw [←m.map_eq]
  exact (integral_map m.measurable.aemeasurable y.aestronglyMeasurable).symm

theorem testTransport (p:Kernels Q K a) {h:E→Ω} (m:MeasurePreserving h μ π)
    (l:∀t,Measurable (Z t)) :
    Tested μ (fun u=>Z u ∘ h) Q ↔ Tested π Z Q := by
  unfold Tested
  have y (s t:ℝ) (i:0≤s) (j:s≤t) (G:Finset ℝ) (F:Records X→ℝ) (e:Continuous F)
      (w:Uses G s F) (f:X→ℝ) (c:Continuous f) :=
    And.intro (w.transport e c m l a t)
      (w.transport e ((p.op _ (sub_nonneg.mpr j)).continuous _ c) m l a s)
  constructor
  · intro z s t i j G F e w f c
    have b:=y _ _ i j _ _ e w _ c
    exact b.1.symm.trans ((z _ _ i j G _ e w _ c).trans b.2)
  intro z s t i j G F e w f c
  have b:=y _ _ i j _ _ e w _ c
  exact b.1.trans ((z _ _ i j G _ e w _ c).trans b.2.symm)

theorem RegularProcess.pullback (g:RegularProcess π Z τ Q K a x S z) (p:Kernels Q K a)
    {h:E→Ω} (m:MeasurePreserving h μ π) :
    RegularProcess μ (fun u=>Z u ∘ h) (τ ∘ h) Q K a x S z := by
  have l:Absorbed μ (fun u=>Z u ∘ h) (τ ∘ h) K a x:=by
    refine ⟨fun _=>(g.coordinates _).comp m.measurable,?_,fun ω=>g.visits (h ω)⟩
    intro t i
    rw [←Measure.map_map (g.coordinates _) m.measurable,m.map_eq,g.marginal _ i]
  have y:=(testTransport p m g.coordinates).mpr g.tests
  have d:=g.toAbsorbed.first
  have u:Integrable τ π:=by rw [←d];exact g.integrable
  have w:Integrable (τ ∘ h) μ:=by
    apply Integrable.comp_measurable _ m.measurable
    rw [m.map_eq]
    exact u
  have v:(∫ ω,τ (h ω) ∂μ)=z:=by
    rw [←integral_map m.measurable.aemeasurable
      g.toAbsorbed.measurable.aestronglyMeasurable,m.map_eq,←d]
    exact g.expectation
  refine ⟨⟨l,fun _=>g.initial _,y.markov p l.coordinates,?_,?_,?_⟩,
    fun _=>g.regular _,y⟩
  · apply l.hasTail
    intro t i
    rw [←g.marginal _ i,map_measureReal_apply (g.coordinates _) (measurableSet_singleton _).compl]
    have d:Z t ⁻¹' ({a}ᶜ)={ω|t<τ ω}:=by
      ext ω
      exact (lt_iff_not_ge.trans (not_congr (g.toAbsorbed.atTime i ω))).symm
    rw [d]
    exact g.law.mass t i
  · rw [l.first];exact w
  rw [l.first];exact v

#print axioms RegularProcess.pullback

end RealRestart.Transition

