import SemigroupIndependent
import SemigroupExperimentReal

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open MeasureTheory ProbabilityTheory Prism.JunctionLink Arbor
variable {κ:ℝ → Kernel (Space c b d e) (Space c b d e)} {l:Lengths c b d e}
variable {w u v:ℝ→ℝ}

open Filter Topology
variable {H J : Arbor.Tree ℝ} {f:Space c b d e→ℝ}

variable {κ₀:ℝ→Kernel (Space c b d e) (Space c b d e)}
variable {g:Space c b d e→ℝ}

variable {Ω E:Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {π:Measure Ω} [IsProbabilityMeasure π] {μ:Measure E} [IsProbabilityMeasure μ]
variable {Z:ℝ→Ω→Space c b d e} {τ:Ω→ℝ} {D:E→ℝ×Ω×E}

variable {𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ} {𝒰:ℝ→Arbor.Tree ℝ}
variable {𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)} {M:ℝ→ℝ}

/-- A single probability space carrying independent unit-rate exponential
    thresholds and no-reset paths couples all nonnegative reset rates. -/
theorem independentResets (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e))
      (π:Observations c b d e) (Z:ℝ→Records (Space c b d e)→Space c b d e),
      (∀ r:ℝ,0≤r → TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
        (U r).back 0=physicalMean g complete r) ∧
      Experiment (lengths g) T U κ (physicalMean g complete) (π:Measure _) Z
        (delay (target (lengths g)) (start (lengths g)))
        (streams (π:Measure (Records (Space c b d e)))) takeTrial := by
  obtain ⟨p,T,U,κ,h⟩:=diffusions g
  have q:=networkOf g
  obtain ⟨π,Z,y⟩:=(h 0 le_rfl).1.regularStart q le_rfl
  exact ⟨p,T,U,κ,π,Z,fun r i=>⟨(h r i).1,(h r i).2.1⟩,
    (protocol (fun r i=>(h r i).1) (fun r i=>(h r i).2.1) q y (streamsIndependent _)).experiment (fun r i=>(h r i).1) (fun r i=>(h r i).2.1) q p⟩

#print axioms independentResets

end RealRestart.Transition

