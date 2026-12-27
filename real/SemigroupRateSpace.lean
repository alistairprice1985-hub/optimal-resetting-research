import SemigroupSharedClock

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

/-- Carry the rate as an additional coordinate of the independent sequence.
    This deterministic identity applies even to exceptional inputs. -/
def keepRate (d:E→ℝ×Ω×E) (w:ℝ×E) :=
  ((d w.2).1/w.1,(d w.2).2.1,w.1,(d w.2).2.2)

theorem keepMeasurable (k:Measurable d) : Measurable (keepRate d) :=
  ((k.fst.comp measurable_snd).div measurable_fst).prodMk
    ((k.snd.fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (k.snd.snd.comp measurable_snd)))

theorem keepFinished (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (r:ℝ) (e:E) (n:ℕ) :
    finished (keepRate d) τ n (r,e) ↔ finished (atRate d r) τ n e := by
  induction n generalizing e with
  | zero=>rfl
  | succ n ih=>
    simp only [finished,keepRate,atRate]
    exact or_congr Iff.rfl (ih _)

theorem keepCount (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (r:ℝ) (e:E) :
    runCount (keepRate d) τ (r,e)=runCount (atRate d r) τ e := by
  apply Nat.find_congr'
  intro n
  simp only [enough,keepFinished]

theorem keepAttempts (d:E→ℝ×Ω×E) (Z:ℝ→Ω→X) (τ:Ω→ℝ) (r:ℝ) (e:E) (n:ℕ) (t:ℝ) :
    attempts Z τ (keepRate d) (raw Z (keepRate d)) n t (r,e)=
    attempts Z τ (atRate d r) (raw Z (atRate d r)) n t e := by
  induction n generalizing e t with
  | zero=>rfl
  | succ n ih=>
    simp only [attempts,Function.comp_apply,splice,slice,keepRate,atRate]
    split
    · exact ih _ _
    rfl

theorem keepTimes (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (r:ℝ) (e:E) (n:ℕ) :
    attemptTime τ (keepRate d) (rawTime τ (keepRate d)) n (r,e)=
    attemptTime τ (atRate d r) (rawTime τ (atRate d r)) n e := by
  induction n generalizing e with
  | zero=>rfl
  | succ n ih=>
    simp only [attemptTime,Function.comp_apply,spliceTime,keepRate,atRate]
    split
    · exact congrArg (_+·) (ih _)
    rfl

theorem keepPath (d:E→ℝ×Ω×E) (Z:ℝ→Ω→X) (τ:Ω→ℝ) (r:ℝ) (e:E) (t:ℝ) :
    replay Z τ (keepRate d) t (r,e)=replay Z τ (atRate d r) t e := by
  rw [replay,replay,keepCount,keepAttempts]

theorem keepTime (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (r:ℝ) (e:E) :
    replayTime τ (keepRate d) (r,e)=elapsed d τ e r := by
  rw [elapsed,replayTime,replayTime,keepCount,keepTimes]

#print axioms keepTime

end RealRestart.Transition

