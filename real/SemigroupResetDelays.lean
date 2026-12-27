import SemigroupFullReplay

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

variable {N:E→ℕ} {C:ℕ→Λ→ℝ} {h:ℝ}

/-- The delay sequence need only be independent of the search experiment.
    Delays within this sequence may be dependent. -/
structure CommonDelay (ν:Measure Λ) (C:ℕ→Λ→ℝ) (h:ℝ) : Prop where
  measurable : ∀ n,Measurable (C n)
  nonneg : ∀ n η,0≤C n η
  integrable : ∀ n,Integrable (C n) ν
  mean : ∀ n,(∫ η,C n η ∂ν)=h

def totalDelay (N:E→ℕ) (C:ℕ→Λ→ℝ) (w:E×Λ) := ∑ n∈Finset.range (N w.1),C n w.2

theorem CommonDelay.total (g:CommonDelay ν C h) (m:Measurable N)
    (u:Integrable (fun e=>(N e:ℝ)) μ) :
    Integrable (totalDelay N C) (μ.prod ν) ∧
      (∫ w,totalDelay N C w ∂μ.prod ν)=(∫ e,(N e:ℝ) ∂μ)*h := by
  have l:Measurable (fun w:ℕ×Λ=>∑n∈Finset.range w.1,C n w.2):=
    measurable_from_prod_countable_right (fun k=>
      Finset.measurable_fun_sum (Finset.range k) (fun n _=>g.measurable n))
  have y:Measurable (totalDelay N C):=l.comp ((m.comp measurable_fst).prodMk measurable_snd)
  have d (e:E):(∫ η,totalDelay N C (e,η) ∂ν)=(N e:ℝ)*h:=by
    change (∫ η,∑ n∈Finset.range (N e),C n η ∂ν)=_
    rw [integral_finset_sum (Finset.range (N e)) (fun i _=>g.integrable i)]
    simp [g.mean]
  have v (e:E) (η:Λ):‖totalDelay N C (e,η)‖=totalDelay N C (e,η):=by
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact Finset.sum_nonneg (fun n _=>g.nonneg n _)
  have k:Integrable (totalDelay N C) (μ.prod ν):=by
    apply (integrable_prod_iff y.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun e=>integrable_finset_sum (Finset.range (N e)) (fun n _=>g.integrable n)),?_⟩
    simp_rw [v,d]
    exact u.mul_const _
  refine ⟨k,?_⟩
  rw [integral_prod _ k]
  simp_rw [d,integral_mul_const]

theorem FullReplay.randomOverhead (g:FullReplay r π Z τ μ d R H a o T v)
    (m:Measurable τ) (y:CommonDelay ν C h) :
    Integrable (fun w:E×Λ=>replayTime τ d w.1+totalDelay (resets d τ) C w) (μ.prod ν) ∧
      (∫ w:E×Λ,replayTime τ d w.1+totalDelay (resets d τ) C w ∂μ.prod ν)=(1+h*r)*v := by
  obtain ⟨k,b⟩:=y.total (resetsMeasurable g.independent.measurable m) g.integrable
  have f:=g.law.integrable
  have a₀:=g.law.expectation
  rw [g.law.toAbsorbed.first] at f a₀
  refine ⟨(f.comp_fst ν).add k,?_⟩
  rw [integral_add (f.comp_fst ν) k,integral_fun_fst,probReal_univ,one_smul,a₀,b,g.mean]
  grind

#print axioms FullReplay.randomOverhead

end RealRestart.Transition

