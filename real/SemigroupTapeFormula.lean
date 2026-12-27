import SemigroupThreshold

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

def FirstWin (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) (r:ℝ) (n:ℕ) :=
  r*duration d τ e n≤threshold d e n ∧
  ∀k<n,threshold d e k<r*duration d τ e k

theorem FirstWin.unique {e:E} (b:FirstWin d τ e r n) (c:FirstWin d τ e r m) : n=m := by
  rcases lt_trichotomy n m with i|i|i
  · exact (not_lt.mpr b.1 (c.2 _ i)).elim
  · exact i
  exact (not_lt.mpr c.1 (b.2 _ i)).elim

namespace PositiveTape
variable {e:E} (p:PositiveTape d e)
include p

theorem firstWin (i:0<r) (y:completes d τ e r) :
    FirstWin d τ e r (resetNumber d τ e r) := by
  let n:=resetNumber d τ e r
  have d₀:¬finished (atRate d r) τ n e:=(resetsCount y n).mp le_rfl
  have d₁:finished (atRate d r) τ (n+1) e:=by
    by_contra k
    exact Nat.not_succ_le_self n ((resetsCount y (n+1)).mpr k)
  have h (k:ℕ) (u:k<n) :threshold d e k<r*duration d τ e k:=by
    by_contra! z
    exact d₀ ((p.thresholdTest i τ n).mpr ⟨k,u,z⟩)
  obtain ⟨k,b,g⟩:=(p.thresholdTest i τ _).mp d₁
  have j:k=n:=by
    by_contra v
    exact not_lt.mpr g (h k (by omega))
  rw [j] at g
  exact ⟨g,h⟩

theorem cost (i:0<r) (k:FirstWin d τ e r n) (α:E→ℝ) :
    r*attemptTime τ (atRate d r) α (n+1) e=spent d e n+r*duration d τ e n := by
  induction n generalizing e with
  | zero=>
    have b:τ (atRate d r e).2.1≤(d e).1/r:=by
      rw [le_div_iff₀ i,mul_comm]
      exact k.1
    rw [attemptTime,Function.comp_apply,spliceTime,p.head i,if_neg (not_lt.mpr b)]
    simp [spent,duration,atRate]
  | succ n ih=>
    have b:(d e).1/r<τ (atRate d r e).2.1:=by
      rw [div_lt_iff₀ i,mul_comm]
      exact k.2 0 (Nat.zero_lt_succ _)
    have y:FirstWin d τ (advance d e) r n:=by
      constructor
      · simpa only [duration,threshold,Function.iterate_succ_apply] using k.1
      intro u h
      simpa only [duration,threshold,Function.iterate_succ_apply] using
        k.2 (u+1) (Nat.succ_lt_succ h)
    have v:=ih p.next y
    rw [attemptTime,Function.comp_apply,spliceTime,p.head i,if_pos b,mul_add,
      mul_comm r ((d e).1/r),div_mul_cancel₀ _ i.ne',spentSucc]
    change (d e).1+r*attemptTime τ (atRate d r) α (n+1) (d e).2.2=_
    rw [v]
    simp only [duration,threshold,Function.iterate_succ_apply,Function.iterate_zero_apply,advance]
    grind

theorem formula (i:0<r) (y:completes d τ e r) :
    r*elapsed d τ e r=spent d e (resetNumber d τ e r)+
      r*duration d τ e (resetNumber d τ e r) := by
  have j:runCount (atRate d r) τ e≤resetNumber d τ e r+1:=by
    unfold resetNumber resets
    omega
  have w:elapsed d τ e r=attemptTime τ (atRate d r) (rawTime τ d) (resetNumber d τ e r+1) e:=
    replayTimeAgrees (p:=id) (d':=atRate d r) (fun _=>rfl) e y j
  rw [w,p.cost i (p.firstWin i y)]

end PositiveTape

#print axioms PositiveTape.formula

end RealRestart.Transition

