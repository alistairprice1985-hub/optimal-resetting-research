import SemigroupTrialSuccess
import SemigroupAttempts
import SemigroupSpliceTests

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

namespace IndependentAttempts
variable (u₀:IndependentAttempts r π μ d)
include u₀

theorem splitLaw (_i:0<r) :
    MeasurePreserving d μ (trial r π μ) := by
  exact (measurePreserving_prodAssoc _ _ _).comp u₀

/-- Exact geometric bound for the number of resets before absorption. -/
theorem count (_i:0<r) (h:Measurable τ) (n:ℕ) :
    μ.real {e|¬finished d τ n e}=(failureRate r π τ)^n := by
  induction n with
  | zero=>simp [finished,probReal_univ]
  | succ n ih=>
    let F:Set E:={e|¬finished d τ n e}
    have f:MeasurableSet F:=(finishedMeasurable u₀.measurable h n).compl
    let D:=failure τ ×ˢ F
    have y:{e|¬finished d τ (n+1) e}=asPair d ⁻¹' D:=by
      ext e
      simp only [finished,D,F,mem_setOf_eq,mem_preimage,asPair,mem_prod,failure,not_or,not_le]
    have v:=map_measureReal_apply (μ:=μ) u₀.1 ((failureMeasurable h).prod f)
    rw [u₀.2,measureReal_prod_prod] at v
    rw [y,←v,pow_succ',←ih]
    rfl

theorem finite (i:0<r) (h:Measurable τ) :
    ∀ᵐ e ∂μ,∃n,finished d τ n e := by
  let C:Set E:={e|¬∃n,finished d τ n e}
  have k (n:ℕ): μ.real C≤failureRate r π τ ^n:=by
    rw [←u₀.count i h n]
    exact measureReal_mono (fun _ g j=>g ⟨n,j⟩)
  have y:=tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤failureRate r π τ from
    measureReal_nonneg) (failureSmall i π h)
  rw [ae_iff,←measureReal_eq_zero_iff]
  exact le_antisymm (ge_of_tendsto y (Eventually.of_forall k)) measureReal_nonneg

end IndependentAttempts

#print axioms IndependentAttempts.count
#print axioms IndependentAttempts.finite

end RealRestart.Transition

