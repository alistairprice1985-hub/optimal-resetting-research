import SemigroupVersionLaw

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

/-- Finite-coordinate test identities transfer to any modification. -/
theorem Tested.transfer (j:Tested π Y Q) (w:∀t:ℝ,0≤t → Z t =ᵐ[π] Y t) :
    Tested π Z Q := by
  intro s t i k G F e p f h
  have u:∀ᵐ ω ∂π,∀ q:↥G,0≤(q:ℝ) → Z q ω=Y q ω:=by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    exact w _
  have d:∀ᵐ ω ∂π, F (bundle Z ω)=F (bundle Y ω):=by
    filter_upwards [u] with ω y
    exact p _ _ (fun q b v _=>y ⟨q,b⟩ v)
  refine Eq.trans ?_ ((j _ _ i k G _ e p _ h).trans ?_)
  · apply integral_congr_ae
    filter_upwards [d,w _ (i.trans k)] with ω q y
    exact congrArg₂ (·*·) q (congrArg f y)
  apply integral_congr_ae
  filter_upwards [d,w _ i] with ω q y
  exact congrArg₂ (·*·) q.symm (congrArg (Q (t-s) f) y.symm)

structure RegularProcess (π:Measure Ω) (Y:ℝ→Ω→X) (τ:Ω→ℝ)
    (Q:ℝ→(X→ℝ)→X→ℝ) (K:ℝ→Kernel X X) (a x:X) (S:ℝ→ℝ) (z:ℝ) : Prop
    extends Paths π Y τ K a x S z where
  regular : ∀ ω,Cadlag (fun t=>Y t ω)
  tests : Tested π Y Q

theorem regularize [Countable ι] (j:Tested π Y Q) (p:Kernels Q K a)
    (v:Criterion Q a H U) (l:Paths π Y τ K a x S z) :
    ∃ Z:ℝ→Ω→X,RegularProcess π Z τ Q K a x S z ∧ (∀t:ℝ,0≤t → Z t =ᵐ[π] Y t) := by
  obtain ⟨D,d,e,h⟩:=measurableCore (regularAe j p l.coordinates v)
  let B:Set Ω:=D ∩ {ω|version Y τ a x D 0 ω=x}
  have m:MeasurableSet B:=d.inter
    ((versionMeasurable v l.toAbsorbed d h 0) (measurableSet_singleton _))
  have k:∀ᵐ ω ∂π,ω∈B:=by
    filter_upwards [e,j.versionLaw p v l.toAbsorbed d e h le_rfl] with ω y f
    exact ⟨y,f.trans (l.initial ω)⟩
  have b:∀ ω∈B,RegularRecord Y H U ω:=fun ω y=>h ω y.1
  let Z:=version Y τ a x B
  have w:∀t:ℝ,0≤t → Z t =ᵐ[π] Y t:=fun _ i=>j.versionLaw p v l.toAbsorbed m k b i
  have y:Tested π Z Q:=j.transfer w
  have r:Absorbed π Z τ K a x:=
    ⟨versionMeasurable v l.toAbsorbed m b,fun t i=>(Measure.map_congr (w t i)).trans
      (l.marginal t i),versionVisits v l.toAbsorbed l.initial b⟩
  have f:firstVisit Z a=firstVisit Y a:=r.first.trans l.toAbsorbed.first.symm
  refine ⟨Z,⟨⟨r,?_,y.markov p r.coordinates,l.law,?_,?_⟩,versionCadlag v b,y⟩,w⟩
  · intro ω
    by_cases g:ω∈B
    · exact (versionAt g le_rfl).trans ((versionAt g.1 le_rfl).symm.trans g.2)
    have u:τ ω≤0 → a=x:=fun q=>((l.toAbsorbed.atTime le_rfl ω).mp q).symm.trans (l.initial ω)
    unfold Z
    rw [version,if_neg g,fallback]
    grind
  · rw [f];exact l.integrable
  rw [f];exact l.expectation

#print axioms regularize

end RealRestart.Transition

