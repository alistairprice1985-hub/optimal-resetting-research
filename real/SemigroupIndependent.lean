import SemigroupHeadTail
import Mathlib.Probability.ProductMeasure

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

abbrev Stream (Ω:Type) := ℕ→ℝ×Ω

def takeTrial (w:Stream Ω):ℝ×Ω×Stream Ω := ((w 0).1,(w 0).2,fun n=>w (n+1))

def streams (π:Measure Ω) : Measure (Stream Ω) :=
  Measure.infinitePi (fun _:ℕ=>(expMeasure 1).prod π)

instance streamsProbability (π:Measure Ω) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (streams π) := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  unfold streams
  infer_instance

theorem streamsIndependent (π:Measure Ω) [IsProbabilityMeasure π] :
    IndependentAttempts 1 π (streams π) takeTrial := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  have b:Boxes ((expMeasure 1).prod π) (streams π):=by
    intro s t m
    exact Measure.infinitePi_pi (fun _:ℕ=>(expMeasure 1).prod π) (fun n _=>m n)
  apply b.uncons
  intro L y
  exact Measure.eq_infinitePi (fun _:ℕ=>(expMeasure 1).prod π) y

#print axioms streamsIndependent

end RealRestart.Transition

