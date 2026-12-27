import SemigroupTapePath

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

theorem rawVisits (l:Absorbed π Z τ K a o) (d:E→ℝ×Ω×E) (n:ℕ) (e:E) :
    {t:ℝ|0≤t ∧ attempts Z τ d (raw Z d) n t e=a}=Ici (attemptTime τ d (rawTime τ d) n e) := by
  induction n generalizing e with
  | zero=>exact l.visits _
  | succ n ih=>
    let u:=attemptTime τ d (rawTime τ d) n (d e).2.2
    let Y:=attempts Z τ d (raw Z d) n
    let b:=ringTime (d e).1
    let ω:=(d e).2.1
    let η:=(d e).2.2
    have k (t:ℝ):0≤t ∧ Y t η=a ↔ u≤t:=Set.ext_iff.mp (ih η) t
    have v:0≤u:=((k u).mpr le_rfl).1
    have i:0<b:=ringPositive _
    have h:=l.nonneg ω
    ext t
    change 0≤t ∧ (if b<τ ω ∧ b≤t then Y (t-b) η else Z t ω)=a ↔
      (if b<τ ω then b+u else τ ω)≤t
    by_cases j:0≤t
    · rw [and_iff_right j]
      split
      · rename_i y
        have l':=k (t-b)
        rw [and_iff_right (sub_nonneg.mpr y.2)] at l'
        rw [l']
        grind
      rw [←l.atTime j]
      grind
    split_ifs <;> grind

theorem replayVisits (l:Absorbed π Z τ K a o) (d:E→ℝ×Ω×E) (e:E) :
    {t:ℝ|0≤t ∧ replay Z τ d t e=a}=Ici (replayTime τ d e) :=
  rawVisits l d _ e

theorem replayAgrees {p:D→E}
    (h:∀e:D,d (p e)=((d' e).1,(d' e).2.1,p (d' e).2.2))
    (e:D) (k:∃n,finished d τ n (p e)) (i:runCount d τ (p e)≤m) (t:ℝ) :
    replay Z τ d t (p e)=attempts Z τ d' B m t e :=
  attemptsAgree h e (runEnds k) le_rfl i t

theorem replayTimeAgrees {p:D→E}
    (h:∀e:D,d (p e)=((d' e).1,(d' e).2.1,p (d' e).2.2))
    (e:D) (k:∃n,finished d τ n (p e)) (i:runCount d τ (p e)≤m) :
    replayTime τ d (p e)=attemptTime τ d' β m e :=
  timesAgree h e (runEnds k) le_rfl i

#print axioms replayVisits
#print axioms replayAgrees

end RealRestart.Transition

