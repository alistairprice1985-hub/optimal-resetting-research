import SemigroupEvents
import SemigroupExpectation
import SemigroupPathSpace

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}
open ProbabilityTheory
variable {Q:ℝ→(X→ℝ)→X→ℝ} {K:ℝ→Kernel X X} {a x:X} {s t u h:ℝ}
variable {μ ν:ProbabilityMeasure (Records X)} {G D:Finset ℝ} {F:Records X→ℝ}

open scoped Classical
variable {S:ℝ→ℝ}

variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω} {Y:ℝ→Ω→X}

open Stopped
variable {τ:Ω→ℝ} {z:ℝ}

/-- The time-zero or later first visit to a point.
    Our hit-set theorem ensures that this infimum is attained. -/
def firstVisit (Y:ℝ→Ω→X) (a:X) (ω:Ω) := sInf {t:ℝ|0≤t ∧ Y t ω=a}

/-- Conditions sufficient to transfer the mean identity between realizations. -/
structure Absorbed (π:Measure Ω) (Y:ℝ→Ω→X) (τ:Ω→ℝ) (K:ℝ→Kernel X X) (a x:X) : Prop where
  coordinates : ∀ t:ℝ,Measurable (Y t)
  marginal : ∀ t:ℝ,0≤t → π.map (Y t)=K t x
  visits : ∀ ω,{t:ℝ|0≤t ∧ Y t ω=a}=Set.Ici (τ ω)

namespace Absorbed
variable (v:Absorbed π Y τ K a x)
include v

theorem first : firstVisit Y a=τ := by
  funext ω
  rw [firstVisit,v.visits,csInf_Ici]

theorem nonneg (ω:Ω) : 0≤τ ω := by
  have h:τ ω∈{t:ℝ|0≤t ∧ Y t ω=a}:=by rw [v.visits];exact le_refl (τ ω)
  exact h.1

theorem atTime (i:0≤t) (ω:Ω) : τ ω≤t ↔ Y t ω=a := by
  change t∈Set.Ici (τ ω) ↔ Y t ω=a
  rw [←v.visits]
  exact ⟨fun h=>h.2,fun h=>⟨i,h⟩⟩

theorem stopping (t:ℝ) : MeasurableSet[past Y t] (τ ⁻¹' Set.Iic t) := by
  by_cases i:0≤t
  · have d:τ ⁻¹' Set.Iic t=Y t ⁻¹' {a}:=Set.ext (fun ω=>v.atTime i ω)
    rw [d]
    unfold past
    refine (le_iSup (fun u:↥(Set.Icc (0:ℝ) t)=>MeasurableSpace.comap (Y u) inferInstance)
      (⟨t,i,le_rfl⟩:↥(Set.Icc (0:ℝ) t))) _ ?_
    exact ⟨{a},measurableSet_singleton _,rfl⟩
  have d:τ ⁻¹' Set.Iic t=∅:=Set.eq_empty_of_forall_notMem
    (fun ω h=>i ((v.nonneg ω).trans h))
  rw [d]
  exact @MeasurableSet.empty Ω (past Y t)

theorem measurable : Measurable τ :=
  measurable_of_Iic (fun t=>cylinderLe Y t _ (pastLe v.coordinates t _ (v.stopping t)))

theorem hasTail (u:∀ t:ℝ,0≤t → (K t x).real ({a}ᶜ)=S t) : HasTail π τ S := by
  refine ⟨v.measurable,v.nonneg,?_⟩
  intro t i
  rw [←u _ i,←v.marginal _ i,map_measureReal_apply (v.coordinates _) (measurableSet_singleton _).compl]
  have y:{ω|t<τ ω}=Y t ⁻¹' ({a}ᶜ):=by
    ext ω
    exact lt_iff_not_ge.trans (not_congr (v.atTime i ω))
  rw [y]

theorem mean [IsProbabilityMeasure π] (u:∀ t:ℝ,0≤t → (K t x).real ({a}ᶜ)=S t)
    (d:Decay S) (y:Stopped.Lifetime S z) : Integrable (firstVisit Y a) π ∧
      (∫ ω,firstVisit Y a ω ∂π)=z := by
  rw [v.first]
  exact (v.hasTail u).expectation d y

end Absorbed

structure Paths (π:Measure Ω) (Y:ℝ→Ω→X) (τ:Ω→ℝ) (K:ℝ→Kernel X X)
    (a x:X) (S:ℝ→ℝ) (z:ℝ) : Prop extends Absorbed π Y τ K a x where
  initial : ∀ ω,Y 0 ω=x
  markov : Markov π Y K
  law : HasTail π τ S
  integrable : Integrable (firstVisit Y a) π
  expectation : (∫ ω,firstVisit Y a ω ∂π)=z

theorem TailLaw.paths (j:TailLaw Q K a x μ S) (d:Decay S) (y:Stopped.Lifetime S z) :
    Paths (μ:Measure (Records X)) (trajectory a x) (delay a x) K a x S z := by
  have v:Absorbed (μ:Measure (Records X)) (trajectory a x) (delay a x) K a x :=
    ⟨trajectoryMeasurable _ _,fun _ i=>j.actualMarginal i,hitSet _ _⟩
  obtain ⟨f,g⟩:=v.mean j.survival d y
  exact ⟨v,trajectoryInitial _ _,j.tested.markov j.kernels (trajectoryMeasurable _ _),
    v.hasTail j.survival,f,g⟩

#print axioms Absorbed.stopping
#print axioms Absorbed.mean
#print axioms TailLaw.paths

end RealRestart.Transition

