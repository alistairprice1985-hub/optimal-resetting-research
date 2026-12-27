import SemigroupAttempts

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

def enough (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (n:ℕ) (e:E) :=
  finished d τ n e ∨ ¬∃m,finished d τ m e

theorem enoughSomewhere (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) : ∃n,enough d τ n e := by
  by_cases h:∃m,finished d τ m e
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

def runCount (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) := Nat.find (enoughSomewhere d τ e)

theorem runEnds {e:E} (y:∃n,finished d τ n e) : finished d τ (runCount d τ e) e :=
  (Nat.find_spec (enoughSomewhere d τ e)).resolve_right (not_not.mpr y)

theorem runCountMeasurable (u:Measurable d) (h:Measurable τ) : Measurable (runCount d τ) := by
  apply measurable_find (enoughSomewhere d τ)
  intro n
  have p:MeasurableSet {e|∃m,finished d τ m e}:=by
    rw [setOf_exists]
    exact .iUnion (finishedMeasurable u h)
  exact (finishedMeasurable u h n).union p.compl

def raw (Z:ℝ→Ω→X) (d:E→ℝ×Ω×E) (t:ℝ) (e:E):=Z t (d e).2.1

def rawTime (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (e:E):=τ (d e).2.1

/-- A path read entirely from successive clock samples and no-reset paths.
    Empty success sets, which occur only on null inputs, use the first path. -/
def replay (Z:ℝ→Ω→X) (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (t:ℝ) (e:E) :=
  attempts Z τ d (raw Z d) (runCount d τ e) t e

def replayTime (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (e:E) :=
  attemptTime τ d (rawTime τ d) (runCount d τ e) e

theorem rawRegular (d:E→ℝ×Ω×E) (τ:Ω→ℝ)
    (l:∀ω,Cadlag (fun t=>Z t ω)) (n:ℕ) (e:E) :
    Cadlag (fun t=>attempts Z τ d (raw Z d) n t e) := by
  induction n generalizing e with
  | zero=>exact l _
  | succ n ih=>exact spliceCadlag (τ:=τ) (Z:=Z) (Y:=attempts Z τ d (raw Z d) n) l ih (d e)

theorem rawMeasurable (u:Measurable d)
    (l:RegularProcess π Z τ Q K a o S z) (t:ℝ) (n:ℕ) :
    Measurable (attempts Z τ d (raw Z d) n t) := by
  induction n generalizing t with
  | zero=>exact (l.coordinates _).comp u.snd.fst
  | succ n ih=>
    exact (spliceMeasurable l.toAbsorbed ih (rawRegular d τ l.regular n) t).comp u

theorem replayMeasurable (u:Measurable d)
    (l:RegularProcess π Z τ Q K a o S z) (t:ℝ) : Measurable (replay Z τ d t) := by
  have y:Measurable (fun w:E×ℕ=>attempts Z τ d (raw Z d) w.2 t w.1):=
    measurable_from_prod_countable_left (fun n=>rawMeasurable u l t n)
  exact y.comp (measurable_id.prodMk (runCountMeasurable u l.toAbsorbed.measurable))

theorem replayCadlag (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (l:∀ω,Cadlag (fun t=>Z t ω)) (e:E) :
    Cadlag (fun t=>replay Z τ d t e) := rawRegular d τ l _ e

theorem replayInitial (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (l:∀ω,Z 0 ω=o) (e:E) :
    replay Z τ d 0 e=o := by
  unfold replay
  cases runCount d τ e with
  | zero=>exact l _
  | succ n=>exact spliceInitial (τ:=τ) (Y:=attempts Z τ d (raw Z d) n) l (d e)

#print axioms replayMeasurable
#print axioms replayCadlag

end RealRestart.Transition

