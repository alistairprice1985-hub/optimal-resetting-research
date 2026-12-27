import SemigroupStrongMarkov
import SemigroupStopHistory
import Mathlib.Probability.Process.HittingTime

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

/-- The uncompleted natural filtration from the deterministic-time Markov theorem. -/
def pastFiltration (m:∀ t,Measurable (Y t)) : Filtration ℝ (inferInstance : MeasurableSpace Ω) :=
  ⟨past Y,pastMonotone Y,fun t=>(pastLe m t).trans (cylinderLe Y t)⟩

theorem Absorbed.mathlibHit (h:Absorbed π Y τ K a x) :
    hittingAfter Y {a} 0=fun ω=>(τ ω:WithTop ℝ) := by
  funext ω
  have i:=h.nonneg ω
  have v:Y (τ ω) ω=a:=(h.atTime i _).mp le_rfl
  simp only [hittingAfter_def,Set.mem_singleton_iff,if_pos (show ∃ j:ℝ,0≤j ∧ Y j ω=a from ⟨_,i,v⟩),
    h.visits,csInf_Ici]

theorem Absorbed.stopTime (h:Absorbed π Y τ K a x) :
    IsStoppingTime (pastFiltration h.coordinates) (hittingAfter Y {a} 0) := by
  rw [h.mathlibHit]
  intro t
  simp only [WithTop.coe_le_coe]
  exact h.stopping t

variable {σ:Ω→ℝ} {E:Set Ω}

theorem Stopping.mathlib (v:Stopping Y σ) (m:∀t,Measurable (Y t)) :
    IsStoppingTime (pastFiltration m) (fun ω=>(σ ω:WithTop ℝ)) := by
  intro t
  simp only [WithTop.coe_le_coe]
  exact v.2 t

theorem Known.measurable (v:Known Y σ E) (m:∀t,Measurable (Y t)) : MeasurableSet E := by
  have d: E=⋃n:ℕ,E ∩ {ω|roundedIndex σ 1 ω=n}:=by ext ω;simp
  rw [d]
  exact MeasurableSet.iUnion (v.cellMeasurable m zero_lt_one)

theorem knownIff (v:Stopping Y σ) (m:∀t,Measurable (Y t)) :
    MeasurableSet[(v.mathlib m).measurableSpace] E ↔ Known Y σ E := by
  rw [(v.mathlib m).measurableSet]
  simp only [WithTop.coe_le_coe]
  exact ⟨fun q=>q.2,fun q=>⟨q.measurable m,q⟩⟩

theorem Stopping.current (v:Stopping Y σ) (m:∀t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) :
    Measurable[(v.mathlib m).measurableSpace] (fun ω=>Y (σ ω) ω) :=
  fun _ u=>(knownIff v m).mpr (v.currentKnown c u)

theorem RegularProcess.atStop (g:RegularProcess π Y τ Q K a x S z) (p:Kernels Q K a)
    (v:Stopping Y σ) (i:0≤t) (D:Set X) (d:MeasurableSet D) :
    Measurable[(v.mathlib g.coordinates).measurableSpace] (fun ω=>K t (Y (σ ω) ω) D) ∧
      ∀E:Set Ω,MeasurableSet[(v.mathlib g.coordinates).measurableSpace] E →
        π (E ∩ {ω|Y (σ ω+t) ω∈D})=∫⁻ ω in E,K t (Y (σ ω) ω) D ∂π := by
  refine ⟨((K t).measurable_coe d).comp (v.current g.coordinates g.regular),?_⟩
  intro E h
  exact (g.strongMarkov p _ v _ i).2 _ ((knownIff v g.coordinates).mp h) _ d

#print axioms RegularProcess.atStop
#print axioms Absorbed.stopTime

end RealRestart.Transition

