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

/-- Expected number of accepted reset rings. The additional trial counted
    by N+1 is the final one reaching the target. -/
theorem geometricMean {N:E→ℕ} {p:ℝ} (m:Measurable N)
    (h:0≤p) (i:p<1) (w:∀n:ℕ,μ.real {e|n≤N e}=p^n) :
    Integrable (fun e=>(N e:ℝ)) μ ∧ (∫ e,(N e:ℝ) ∂μ)=p/(1-p) := by
  let F (n:ℕ):E→ℝ:={e|n≤N e}.indicator 1
  have d (n:ℕ):MeasurableSet {e|n≤N e}:=measurableSet_le measurable_const m
  have k (n:ℕ):Integrable (F n) μ:=(integrable_const _).indicator (d n)
  have z (n:ℕ) (e:E): ‖F n e‖=F n e:=by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    simp only [F,Set.indicator,Pi.one_apply]
    split <;> grind
  have u (n:ℕ):(∫ e,F n e ∂μ)=p^n:=(integral_indicator_one (d n)).trans (w n)
  have b (e:E):(∑' n,F n e)=(N e:ℝ)+1:=by
    rw [tsum_eq_sum (s:=Finset.range (N e+1))]
    · have y:∀ n∈Finset.range (N e+1),F n e=1:=by
        intro n j
        exact Set.indicator_of_mem (show e∈{e|n≤N e} from Nat.le_of_lt_succ (Finset.mem_range.mp j)) (1:E→ℝ)
      rw [Finset.sum_congr rfl y]
      simp
    intro n j
    exact Set.indicator_of_notMem (show e∉{e|n≤N e}
      from fun t=>j (Finset.mem_range.mpr (Nat.lt_succ_of_le t))) _
  have v:Summable (fun n=>∫ e,‖F n e‖ ∂μ):=by
    simp_rw [z,u]
    exact summable_geometric_of_lt_one h i
  have t:=(hasSum_integral_of_summable_integral_norm k v)
  simp_rw [u,b] at t
  have c:=t.unique (hasSum_geometric_of_lt_one h i)
  have g:Integrable (fun e=>(N e:ℝ)+1) μ:=by
    by_contra j
    rw [integral_undef j] at c
    exact (inv_pos.mpr (sub_pos.mpr i)).ne c
  have q:Integrable (fun e=>(N e:ℝ)) μ:=by
    simpa only [Pi.sub_def,add_sub_cancel_right] using g.sub (integrable_const (1:ℝ))
  rw [integral_add q (integrable_const _),integral_const,probReal_univ,one_smul] at c
  refine ⟨q,(eq_div_iff (sub_pos.mpr i).ne').mpr ?_⟩
  have e:=(inv_mul_cancel₀ (sub_pos.mpr i).ne')
  grind

theorem IndependentAttempts.mean (l:IndependentAttempts r π μ d)
    (i:0<r) (h:Measurable τ) :
    Integrable (fun e=>(Transition.resets d τ e:ℝ)) μ ∧
      (∫ e,(Transition.resets d τ e:ℝ) ∂μ)=failureRate r π τ/(1-failureRate r π τ) :=
  geometricMean (resetsMeasurable l.measurable h) measureReal_nonneg
    (failureSmall i π h) (l.resets i h)

#print axioms IndependentAttempts.mean

end RealRestart.Transition

