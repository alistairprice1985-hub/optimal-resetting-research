import SemigroupTapeFormula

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

variable {e:E}

theorem FirstWin.ordered (h:∀ω,0≤τ ω) (i:r≤s)
    (p:FirstWin d τ e r n) (b:FirstWin d τ e s m) : n≤m := by
  by_contra! z
  have k:0≤duration d τ e m:=h _
  exact not_lt.mpr ((mul_le_mul_of_nonneg_right i k).trans b.1) (p.2 m z)

theorem FirstWin.leftStable (p:FirstWin d τ e r n) (h:∀ω,0≤τ ω) :
    ∀ᶠ t in 𝓝[≤] r,FirstWin d τ e t n := by
  have d₀:∀ᶠ t in 𝓝[≤] r,∀k∈Finset.range n,threshold d e k<t*duration d τ e k:=by
    apply (eventually_all_finset _).mpr
    intro k j
    have g:=p.2 _ (Finset.mem_range.mp j)
    exact mem_nhdsWithin_of_mem_nhds
      ((continuous_id.mul (continuous_const (y:=duration d τ e k))).continuousAt
        (lt_mem_nhds g))
  filter_upwards [d₀,self_mem_nhdsWithin] with t y j
  exact ⟨(mul_le_mul_of_nonneg_right (mem_Iic.mp j) (show 0≤duration d τ e n from h _)).trans p.1,
    fun k u=>y k (Finset.mem_range.mpr u)⟩

theorem FirstWin.orderedCost (p:FirstWin d τ e r n) (q:FirstWin d τ e s m)
    (a:PositiveTape d e) (h:∀ω,0≤τ ω) (j:0≤s) (i:r≤s) :
    spent d e n+r*duration d τ e n≤spent d e m+s*duration d τ e m := by
  rcases (FirstWin.ordered h i p q).eq_or_lt with k|k
  · subst m
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right i (show 0≤duration d τ e n from h _))
  have b:spent d e n+r*duration d τ e n≤spent d e (n+1):=by
    rw [spent,spent,Finset.sum_range_succ]
    exact add_le_add le_rfl p.1
  exact b.trans ((a.spentMono k).trans
    (le_add_of_nonneg_right (mul_nonneg j (show 0≤duration d τ e m from h _))))

/-- All-rate statements hold simultaneously, on one event. The scaled
    lifetime and the number of resets are nondecreasing sample by sample.
    The unscaled lifetime is left continuous. -/
structure JointTrace (d:E→ℝ×Ω×E) (τ:Ω→ℝ) (e:E) : Prop where
  positive : PositiveTape d e
  finite : ∀r:ℝ,0<r → completes d τ e r
  first : ∀r:ℝ,0<r → FirstWin d τ e r (resetNumber d τ e r)
  time : ∀r:ℝ,0<r → r*elapsed d τ e r=spent d e (resetNumber d τ e r)+
    r*duration d τ e (resetNumber d τ e r)
  numberMono : MonotoneOn (resetNumber d τ e) (Ioi 0)
  timeMono : MonotoneOn (fun r=>r*elapsed d τ e r) (Ioi 0)
  stable : ∀r:ℝ,0<r → ∀ᶠ s in 𝓝[≤] r,resetNumber d τ e s=resetNumber d τ e r
  left : ∀r:ℝ,0<r → ContinuousWithinAt (elapsed d τ e) (Iic r) r

theorem PositiveTape.joint (p:PositiveTape d e) (h:∀ω,0≤τ ω)
    (c:∀r:ℝ,0<r → completes d τ e r) : JointTrace d τ e := by
  have f (r:ℝ) (i:0<r):=p.firstWin i (c r i)
  have g (r:ℝ) (i:0<r):=p.formula i (c r i)
  have v (r:ℝ) (i:0<r) : ∀ᶠ s in 𝓝[≤] r,resetNumber d τ e s=resetNumber d τ e r:=by
    filter_upwards [(f r i).leftStable h,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds i)] with s u j
    exact (f s j).unique u
  refine ⟨p,c,f,g,fun r i s j k=>FirstWin.ordered h k (f r i) (f s j),?_,v,?_⟩
  · intro r i s j k
    dsimp only
    rw [g r i,g s j]
    exact (f r i).orderedCost (f s j) p h (mem_Ioi.mp j).le k
  intro r i
  let n:=resetNumber d τ e r
  let H (s:ℝ):=(spent d e n+s*duration d τ e n)/s
  have w:ContinuousAt H r:=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div continuousAt_id i.ne'
  have z (s:ℝ) (j:0<s) (u:resetNumber d τ e s=n):H s=elapsed d τ e s:=by
    unfold H
    rw [div_eq_iff j.ne',mul_comm (elapsed _ _ _ _),g s j,u]
  refine w.continuousWithinAt.congr_of_eventuallyEq ?_ (z r i rfl).symm
  filter_upwards [v r i,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds i)] with s u j
  exact (z s j u).symm

theorem IndependentAttempts.joint (l:IndependentAttempts 1 π μ d)
    (m:Measurable τ) (h:∀ω,0≤τ ω) : ∀ᵐ e ∂μ,JointTrace d τ e :=
  (l.allRates m h).mono (fun _ k=>k.1.joint h k.2)

#print axioms IndependentAttempts.joint

end RealRestart.Transition

