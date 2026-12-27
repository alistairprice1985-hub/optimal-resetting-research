import SemigroupReplayLaw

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

theorem finishedMono (e:E) (k:finished d τ n e) (i:n≤m) : finished d τ m e := by
  induction n generalizing m e with
  | zero=>simp [finished] at k
  | succ n ih=>
    cases m with
    | zero=>omega
    | succ m=>
      exact k.imp_right (fun h=>ih _ h (by omega))

theorem nextSuccess {e:E} (y:∃n,finished d τ n e)
    (k:ringTime (d e).1<τ (d e).2.1) :
    ∃n,finished d τ n (d e).2.2 := by
  obtain ⟨n,h⟩:=y
  cases n with
  | zero=>simp [finished] at h
  | succ n=>exact ⟨n,h.resolve_left (not_le.mpr k)⟩

/-- On every successful tape, read one trial and then use the same rule
    on the tail if a reset is required. Both identities hold for all times
    on one event of full probability. -/
theorem replayStep (Z:ℝ→Ω→X) {e:E} (y:∃n,finished d τ n e) :
    (∀t,replay Z τ d t e=splice Z (replay Z τ d) τ t (d e)) ∧
    replayTime τ d e=spliceTime τ (replayTime τ d) (d e) := by
  let M:=max (runCount d τ e) (runCount d τ (d e).2.2)
  have h:runCount d τ e≤M+1:=(le_max_left _ _).trans (Nat.le_succ _)
  have k:runCount d τ (d e).2.2≤M:=le_max_right _ _
  have f (t:ℝ):replay Z τ d t e=attempts Z τ d (raw Z d) (M+1) t e:=
    replayAgrees (d':=d) (p:=id) (fun _=>rfl) e y h t
  have g:replayTime τ d e=attemptTime τ d (rawTime τ d) (M+1) e:=
    replayTimeAgrees (d':=d) (p:=id) (fun _=>rfl) e y h
  constructor
  · intro t
    rw [f]
    simp only [attempts,Function.comp_apply,splice,slice]
    split
    · rename_i i
      exact (replayAgrees (p:=id) (d':=d) (fun _=>rfl) _ (nextSuccess y i.1) k _).symm
    rfl
  rw [g]
  simp only [attemptTime,Function.comp_apply,spliceTime]
  split
  · rename_i i
    congr 1
    exact (replayTimeAgrees (p:=id) (d':=d) (fun _=>rfl) _ (nextSuccess y i) k).symm
  rfl

/-- The number of accepted reset rings, prior to absorption. -/
def resets (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E):=runCount d τ e-1

theorem resetsMeasurable (u:Measurable d) (h:Measurable τ) : Measurable (resets d τ) :=
  (measurable_of_countable (fun n:ℕ=>n-1)).comp (runCountMeasurable u h)

theorem resetsCount {e:E} (y:∃n,finished d τ n e) (n:ℕ) :
    n≤resets d τ e ↔ ¬finished d τ n e := by
  have h:=runEnds y
  have z:0<runCount d τ e:=by
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k] at h
    exact h
  unfold resets
  constructor
  · intro i b
    have w:runCount d τ e≤n:=Nat.find_min' (enoughSomewhere d τ e) (Or.inl b)
    omega
  intro k
  have w:¬runCount d τ e≤n:=fun b=>k (finishedMono _ h b)
  omega

theorem IndependentAttempts.resets (l:IndependentAttempts r π μ d)
    (i:0<r) (h:Measurable τ) (n:ℕ) :
    μ.real {e|n≤Transition.resets d τ e}=failureRate r π τ ^n := by
  rw [←l.count i h n,measureReal_def,measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [l.finite i h] with e y
  exact propext (resetsCount y n)

#print axioms replayStep
#print axioms IndependentAttempts.resets

end RealRestart.Transition

