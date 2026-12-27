import SemigroupReplayStep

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

theorem scaleExp (i:0<r) :
    MeasurePreserving (fun b:ℝ=>b/r) (expMeasure 1) (expMeasure r) := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  letI:=isProbabilityMeasure_expMeasure i
  have m:Measurable (fun b:ℝ=>b/r):=measurable_id.div_const _
  letI:=Measure.isProbabilityMeasure_map (μ:=expMeasure 1) m.aemeasurable
  refine ⟨m,Measure.eq_of_cdf _ _ ?_⟩
  ext t
  have h:(fun b:ℝ=>b/r) ⁻¹' Iic t=Iic (t*r):=Set.ext (fun _=>div_le_iff₀ i)
  rw [cdf_eq_real,map_measureReal_apply m measurableSet_Iic,h,←cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one,cdf_expMeasure_eq i,one_mul,mul_comm t]
  simp only [mul_nonneg_iff_of_pos_left i]

/-- Use a common tape of unit-rate exponential thresholds at every rate. -/
def atRate (d:E→ℝ×Ω×E) (r:ℝ) (e:E) := ((d e).1/r,(d e).2)

theorem IndependentAttempts.scaled (l:IndependentAttempts 1 π μ d) (i:0<r) :
    IndependentAttempts r π μ (atRate d r) := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  exact (((scaleExp i).prod (MeasurePreserving.id π)).prod (MeasurePreserving.id μ)).comp l

def advance (d:E→ℝ×Ω×E) (e:E):=(d e).2.2

theorem IndependentAttempts.tail (l:IndependentAttempts 1 π μ d) :
    MeasurePreserving (advance d) μ μ := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  have h:MeasurePreserving Prod.snd (((expMeasure 1).prod π).prod μ) μ:=measurePreserving_snd
  exact h.comp l

theorem IndependentAttempts.positive (l:IndependentAttempts 1 π μ d) :
    ∀ᵐ e ∂μ,0<(d e).1 := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  have h:MeasurePreserving (fun e=>(d e).1) μ (expMeasure 1):=
    measurePreserving_fst.comp (l.splitLaw zero_lt_one)
  exact h.quasiMeasurePreserving.tendsto_ae.eventually (expPositive zero_lt_one)

def PositiveTape (d:E→ℝ×Ω×E) (e:E) := ∀n:ℕ,0<(d ((advance d)^[n] e)).1

theorem IndependentAttempts.positiveAll (l:IndependentAttempts 1 π μ d) :
    ∀ᵐ e ∂μ,PositiveTape d e := by
  unfold PositiveTape
  rw [ae_all_iff]
  intro n
  induction n with
  | zero=>exact l.positive
  | succ n ih=>
    simp only [Function.iterate_succ_apply]
    exact l.tail.quasiMeasurePreserving.tendsto_ae.eventually ih

theorem PositiveTape.next {e:E} (h:PositiveTape d e) : PositiveTape d (d e).2.2 := by
  intro n
  simpa only [Function.iterate_succ_apply,advance] using h (n+1)

theorem PositiveTape.head {e:E} (h:PositiveTape d e) (i:0<r) :
    ringTime (atRate d r e).1=(d e).1/r :=
  if_pos (div_pos (show 0<(d e).1 from h 0) i)

#print axioms IndependentAttempts.scaled
#print axioms IndependentAttempts.positiveAll

end RealRestart.Transition

