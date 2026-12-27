import SemigroupDifferenceLimit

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

variable {h a₀ m l:ℝ} {M:ℝ→ℝ}

namespace RateSignature
variable (p:RateSignature π τ M r)
include p

theorem cappedLimit (n:ℕ) :
    Tendsto (fun h=>∫ ω,min (retained h (τ ω)^2) (n:ℝ) ∂π) (𝓝[>] 0)
      (𝓝 (∫ ω,min ((τ ω)^2) (n:ℝ) ∂π)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _=>(n:ℝ))
    (Eventually.of_forall (fun h=>((((retainedMeasurable h).comp p.measurable).pow_const 2).min
      measurable_const).aestronglyMeasurable)) ?_ (integrable_const _) ?_
  · filter_upwards with h
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  filter_upwards with ω
  exact ((retainedTends (p.nonneg ω)).pow 2).min tendsto_const_nhds

theorem secondIntegrable (y:RightSlope M r l) :
    Integrable (fun ω=>τ ω^2) π := by
  apply integrableByCaps (p.measurable.pow_const 2) (fun _=>sq_nonneg _) (z:=2*(M r^2-l))
  intro n
  apply le_of_tendsto_of_tendsto (p.cappedLimit n) (p.retainedSecondLimit y)
  filter_upwards [eventually_mem_nhdsWithin] with h i
  exact integral_mono (capIntegrable (((retainedMeasurable h).comp p.measurable).pow_const 2)
    (fun _=>sq_nonneg _) n) (p.retainedSecond i).1 (fun _=>min_le_left _ _)

theorem secondMoment (y:RightSlope M r l) :
    (∫ ω,τ ω^2 ∂π)=2*(M r^2-l) := by
  refine tendsto_nhds_unique ?_ (p.retainedSecondLimit y)
  refine tendsto_integral_filter_of_dominated_convergence (fun ω=>τ ω^2)
    (Eventually.of_forall (fun h=>(((retainedMeasurable h).comp p.measurable).pow_const
      2).aestronglyMeasurable)) ?_ (p.secondIntegrable y) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h i
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have b:=retainedBounds i (p.nonneg ω)
    exact pow_le_pow_left₀ b.1 b.2.2 _
  filter_upwards with ω
  exact (retainedTends (p.nonneg ω)).pow 2

theorem variance (y:RightSlope M r l) :
    Integrable (fun ω=>(τ ω-M r)^2) π ∧
      (∫ ω,(τ ω-M r)^2 ∂π)=M r^2-2*l := by
  have e (ω:Ω):(τ ω-M r)^2=τ ω^2-2*M r*τ ω+M r^2:=by grind
  have j:=p.secondIntegrable y
  have k:=p.integrable.const_mul (2*M r)
  simp_rw [e]
  refine ⟨(j.sub k).add (integrable_const _),?_⟩
  have u:Integrable (fun ω=>τ ω^2-2*M r*τ ω) π:=j.sub k
  rw [integral_add u (integrable_const _),integral_sub j k,
    integral_const_mul,p.mean,p.secondMoment y,integral_const,probReal_univ,one_smul]
  grind

end RateSignature
#print axioms RateSignature.variance

end RealRestart.Transition

