import SemigroupSpliceHistory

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

/-- A finite number of attempts followed by a continuation A. -/
def attempts (Z:ℝ→Ω→X) (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (A:ℝ→E→X) : ℕ→ℝ→E→X
  | 0=>A
  | n+1=>fun t=>splice Z (attempts Z τ d A n) τ t ∘ d

def attemptTime (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (α:E→ℝ) : ℕ→E→ℝ
  | 0=>α
  | n+1=>spliceTime τ (attemptTime τ d α n) ∘ d

/-- A completion requires the target to beat the reset clock on at least
    one of the first n trials. -/
def finished (d:E→ℝ×Ω×E) (τ:Ω→ℝ) : ℕ→E→Prop
  | 0=>fun _=>False
  | n+1=>fun e=>τ (d e).2.1≤ringTime (d e).1 ∨ finished d τ n (d e).2.2

theorem finishedMeasurable (u:Measurable d) (h:Measurable τ) (n:ℕ) :
    MeasurableSet {e|finished d τ n e} := by
  induction n with
  | zero=>simp [finished]
  | succ n ih=>
    exact (measurableSet_le (h.comp u.snd.fst) (ringMeasurable.comp u.fst)).union
      (u.snd.snd ih)

variable {k₁:ℕ}

theorem attemptsAgree {p:D→E}
    (h:∀e: D,d (p e)=((d' e).1,(d' e).2.1,p (d' e).2.2))
    (e:D) (k:finished d τ n (p e)) (i:n≤m) (j:n≤k₁) (t:ℝ) :
    attempts Z τ d A m t (p e)=attempts Z τ d' B k₁ t e := by
  induction n generalizing m k₁ t e with
  | zero=>simp [finished] at k
  | succ n ih=>
    cases m with
    | zero=>omega
    | succ m=>
      cases k₁ with
      | zero=>omega
      | succ k₁=>
        simp only [finished,h] at k
        simp only [attempts,Function.comp_apply,h,splice,slice]
        split
        · rename_i g
          exact ih _ (k.resolve_left (not_le.mpr g.1)) (by omega) (by omega) _
        rfl

theorem timesAgree {p:D→E}
    (h:∀e: D,d (p e)=((d' e).1,(d' e).2.1,p (d' e).2.2))
    (e:D) (k:finished d τ n (p e)) (i:n≤m) (j:n≤k₁) :
    attemptTime τ d α m (p e)=attemptTime τ d' β k₁ e := by
  induction n generalizing m k₁ e with
  | zero=>simp [finished] at k
  | succ n ih=>
    cases m with
    | zero=>omega
    | succ m=>
      cases k₁ with
      | zero=>omega
      | succ k₁=>
        simp only [finished,h] at k
        simp only [attemptTime,Function.comp_apply,h,spliceTime]
        split
        · rename_i g
          congr 1
          exact ih _ (k.resolve_left (not_le.mpr g)) (by omega) (by omega)
        rfl

#print axioms attemptsAgree
#print axioms timesAgree

end RealRestart.Transition

