import SemigroupSecondDifference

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

def RightSlope (M:ℝ→ℝ) (r l:ℝ) : Prop :=
  Tendsto (fun h=>(M (r+h)-M r)/h) (𝓝[>] 0) (𝓝 l)

theorem doubleTends : Tendsto (fun h:ℝ=>2*h) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  have k:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨by simpa using k.const_mul 2,?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with h i
  change 0<h at i
  exact mul_pos zero_lt_two i

namespace RateSignature
variable (p:RateSignature π τ M r)
include p

theorem adjustedSlope (y:RightSlope M r l) :
    Tendsto (fun h=>(adjusted M r h-M r)/h) (𝓝[>] 0) (𝓝 (l-M r^2)) := by
  have k:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  unfold RightSlope at y
  have m:Tendsto (fun h=>M (r+h)) (𝓝[>] 0) (𝓝 (M r)):=by
    have v:=(y.mul k).add_const (M r)
    rw [mul_zero,zero_add] at v
    apply v.congr'
    filter_upwards [eventually_mem_nhdsWithin] with h i
    change 0<h at i
    simp [div_mul_cancel₀ _ i.ne']
  have z:=(y.sub (m.const_mul (M r))).div ((k.mul m).const_add 1) (by simp)
  rw [zero_mul,add_zero,div_one,←pow_two] at z
  apply z.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h i
  change 0<h at i
  have q:0<1+h*M (r+h):=add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg i.le (p.means _ (add_nonneg p.positive i.le)))
  change ((M (r+h)-M r)/h-M r*M (r+h))/(1+h*M (r+h))=(adjusted M r h-M r)/h
  have u:adjusted M r h*(1+h*M (r+h))=M (r+h):=div_mul_cancel₀ _ q.ne'
  have v:=div_mul_cancel₀ (M (r+h)-M r) i.ne'
  rw [div_eq_div_iff q.ne' i.ne']
  grind

theorem retainedSecondLimit (y:RightSlope M r l) :
    Tendsto (fun h=>∫ ω,retained h (τ ω)^2 ∂π) (𝓝[>] 0) (𝓝 (2*(M r^2-l))) := by
  have z:=p.adjustedSlope y
  have v:=(z.sub ((z.comp doubleTends).const_mul 2)).const_mul 2
  rw [show 2*(l-M r^2-2*(l-M r^2))=2*(M r^2-l) by grind] at v
  apply v.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h i
  change 0<h at i
  rw [(p.retainedSecond i).2]
  have j:0<2*h:=by grind
  have u:=div_mul_cancel₀ (adjusted M r h-M r) i.ne'
  have w:=div_mul_cancel₀ (adjusted M r (2*h)-M r) j.ne'
  apply (eq_div_iff i.ne').mpr
  simp only [Function.comp_apply]
  grind

end RateSignature
#print axioms RateSignature.retainedSecondLimit

end RealRestart.Transition

