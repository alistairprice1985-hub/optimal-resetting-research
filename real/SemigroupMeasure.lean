import SemigroupRiesz
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Defs

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open ProbabilityTheory
open scoped Topology

variable {κ η:Kernel X X}

/-- A Markov kernel realizing a given action on continuous functions. -/
structure Represents (P:(X→ℝ)→X→ℝ) (κ:Kernel X X) : Prop extends IsMarkovKernel κ where
  integral : ∀ x:X,∀ f:X→ℝ,Continuous f → (∫ y,f y ∂κ x)=P f x

theorem weakMeasurable {Y:Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ:Y→Measure X) [∀ y,IsProbabilityMeasure (μ y)]
    (v:∀ f:X→ℝ,Continuous f → Continuous (fun y:Y=> ∫ x,f x ∂μ y)) :
    Measurable μ := by
  let ν:Y→ProbabilityMeasure X:=fun y=>⟨μ y,inferInstance⟩
  have h:Continuous ν := ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
    (fun f=>v _ f.continuous)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq
    isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro y
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h.tendsto y) hs

theorem Operator.kernel (p:Operator P) : ∃ κ:Kernel X X,Represents P κ := by
  let μ:X→Measure X:=fun x=>Classical.choose (p.riesz x)
  have h (x:X): IsProbabilityMeasure (μ x) := (Classical.choose_spec (p.riesz x)).1
  have i (x:X) (f:X→ℝ) (v:Continuous f): (∫ y,f y ∂μ x)=P f x :=
    (Classical.choose_spec (p.riesz x)).2 _ v
  have j:Measurable μ:=by
    letI : ∀ x,IsProbabilityMeasure (μ x):=h
    apply weakMeasurable
    intro f v
    rw [show (fun x:X=> ∫ y,f y ∂μ x)=P f by funext x;exact i _ _ v]
    exact p.continuous _ v
  exact ⟨⟨μ,j⟩,⟨h⟩,i⟩

theorem Represents.unique (v:Represents P κ) (w:Represents P η) : κ=η := by
  letI:=v.toIsMarkovKernel
  letI:=w.toIsMarkovKernel
  apply Kernel.ext
  intro x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [v.integral _ _ f.continuous,w.integral _ _ f.continuous]
#print axioms Operator.kernel
#print axioms Represents.unique

end RealRestart.Transition

