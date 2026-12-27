import SemigroupRateCoupling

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

/-- The nth unit-rate exponential threshold, and the nth no-reset duration. -/
def threshold (d:E→ℝ×Ω×E) (e:E) (n:ℕ):=(d ((advance d)^[n] e)).1

def duration (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) (n:ℕ):=τ (d ((advance d)^[n] e)).2.1

def spent (d:E→ℝ×Ω×E) (e:E) (n:ℕ):=∑k∈Finset.range n,threshold d e k

theorem spentSucc (d:E→ℝ×Ω×E) (e:E) (n:ℕ) :
    spent d e (n+1)=spent d (advance d e) n+threshold d e 0 := by
  unfold spent
  rw [Finset.sum_range_succ']
  simp only [threshold,Function.iterate_succ_apply]

theorem PositiveTape.spentMono {e:E} (p:PositiveTape d e) : Monotone (spent d e) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold spent
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (p n).le

theorem PositiveTape.thresholdTest {e:E} (p:PositiveTape d e) (i:0<r) (τ:Ω→ℝ) (n:ℕ) :
    finished (atRate d r) τ n e ↔ ∃k<n,r*duration d τ e k≤threshold d e k := by
  induction n generalizing e with
  | zero=>simp [finished]
  | succ n ih=>
    simp only [finished]
    rw [p.head i,le_div_iff₀ i,mul_comm]
    have y:=ih p.next
    constructor
    · rintro (h|h)
      · exact ⟨0,Nat.zero_lt_succ _,h⟩
      obtain ⟨k,b,g⟩:=y.mp h
      refine ⟨k+1,Nat.succ_lt_succ b,?_⟩
      simpa only [duration,threshold,Function.iterate_succ_apply,advance] using g
    rintro ⟨k,b,g⟩
    cases k with
    | zero=>exact Or.inl g
    | succ k=>
      right
      apply y.mpr
      exact ⟨k,Nat.lt_of_succ_lt_succ b,by
        simpa only [duration,threshold,Function.iterate_succ_apply,advance] using g⟩

def completes (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) (r:ℝ) :=
  ∃n,finished (atRate d r) τ n e

def resetNumber (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) (r:ℝ) := resets (atRate d r) τ e

def elapsed (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) (r:ℝ) := replayTime τ (atRate d r) e

theorem PositiveTape.earlier {e:E} (p:PositiveTape d e) (h:∀ω,0≤τ ω)
    (i:0<r) (j:r≤s) (k:completes d τ e s) :
    completes d τ e r := by
  obtain ⟨n,y⟩:=k
  obtain ⟨u,b,c⟩:=(p.thresholdTest (i.trans_le j) _ _).mp y
  exact ⟨n,(p.thresholdTest i _ _).mpr ⟨u,b,
    (mul_le_mul_of_nonneg_right j (show 0≤duration d τ e u from h _)).trans c⟩⟩

theorem IndependentAttempts.allRates (l:IndependentAttempts 1 π μ d)
    (m:Measurable τ) (h:∀ω,0≤τ ω) :
    ∀ᵐ e ∂μ,PositiveTape d e ∧ ∀ r:ℝ,0<r → completes d τ e r := by
  have y:∀ᵐ e ∂μ,∀n:ℕ,completes d τ e (n+1):=by
    rw [ae_all_iff]
    intro n
    have k:0<(n:ℝ)+1:=add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    exact (l.scaled k).finite k m
  filter_upwards [l.positiveAll,y] with e p g
  refine ⟨p,?_⟩
  intro r i
  obtain ⟨n,v⟩:=exists_nat_gt r
  exact p.earlier h i (show r≤(n:ℝ)+1 by grind) (g n)

#print axioms PositiveTape.thresholdTest
#print axioms IndependentAttempts.allRates

end RealRestart.Transition

