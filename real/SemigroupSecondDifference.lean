import SemigroupSignature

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

/-- Bounded approximations to a nonnegative lifetime. Their squares can
    be integrated exactly from the transform at h and 2h. -/
def retained (h t:ℝ):=(1-Real.exp (-h*t))/h

theorem retainedMeasurable (h:ℝ): Measurable (retained h):=
  (measurable_const.sub ((measurable_const.mul measurable_id).exp)).div_const _

theorem retainedBounds (i:0<h) (j:0≤t) :
    0≤retained h t ∧ t*Real.exp (-h*t)≤retained h t ∧ retained h t≤t := by
  have k:=Real.exp_pos (-h*t)
  have l:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr i.le) j)
  have g:=Real.add_one_le_exp (-h*t)
  have u:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (h*t)) k.le
  rw [←Real.exp_add,show h*t+-h*t=0 by grind,Real.exp_zero] at u
  unfold retained
  refine ⟨div_nonneg (by grind) i.le,(le_div_iff₀ i).mpr ?_,(div_le_iff₀ i).mpr ?_⟩ <;> grind

theorem retainedTends (j:0≤t) : Tendsto (fun h=>retained h t) (𝓝[>] 0) (𝓝 t) := by
  have k:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have l:Tendsto (fun h=>t*Real.exp (-h*t)) (𝓝[>] 0) (𝓝 t):=by
    simpa using ((k.neg.mul_const t).rexp.const_mul t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono (fun _ i=>(retainedBounds i j).2.1))
    (eventually_mem_nhdsWithin.mono (fun _ i=>(retainedBounds i j).2.2))

theorem retainedSquare (i:0<h) (t:ℝ) :
    retained h t ^2=2*(retained h t-retained (2*h) t)/h := by
  have j:0<2*h:=by grind
  have y:retained h t*h=1-Real.exp (-h*t):=div_mul_cancel₀ _ i.ne'
  have z:retained (2*h) t*(2*h)=1-Real.exp (-(2*h)*t):=div_mul_cancel₀ _ j.ne'
  rw [show -(2*h)*t=-h*t+-h*t by grind,Real.exp_add] at z
  apply (eq_div_iff i.ne').mpr
  apply mul_right_cancel₀ i.ne'
  grind

def adjusted (M:ℝ→ℝ) (r h:ℝ):=M (r+h)/(1+h*M (r+h))

namespace RateSignature
variable (p:RateSignature π τ M r)
include p

theorem retainedIntegrable (i:0<h) :
    Integrable (fun ω=>retained h (τ ω)) π :=
  ((integrable_const _).sub (hittingIntegrable i p.measurable p.nonneg)).div_const _

theorem retainedMean (i:0<h) :
    (∫ ω,retained h (τ ω) ∂π)=adjusted M r h := by
  have w:=hittingIntegrable (π:=π) i p.measurable p.nonneg
  have z:0<1+h*M (r+h):=add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg i.le (p.means _ (add_nonneg p.positive i.le)))
  have k:=p.forward _ i
  unfold hittingTransform at k
  unfold retained adjusted
  rw [integral_div,integral_sub (integrable_const _) w,integral_const,probReal_univ,
    one_smul,k,div_eq_div_iff i.ne' z.ne']
  have :=inv_mul_cancel₀ z.ne'
  grind

theorem retainedSecond (i:0<h) :
    Integrable (fun ω=>retained h (τ ω)^2) π ∧
      (∫ ω,retained h (τ ω)^2 ∂π)=2*(adjusted M r h-adjusted M r (2*h))/h := by
  have j:0<2*h:=by grind
  simp_rw [retainedSquare i]
  refine ⟨(((p.retainedIntegrable i).sub (p.retainedIntegrable j)).const_mul _).div_const _,?_⟩
  rw [integral_div,integral_const_mul,integral_sub (p.retainedIntegrable i)
    (p.retainedIntegrable j),p.retainedMean i,p.retainedMean j]

end RateSignature
#print axioms RateSignature.retainedSecond

end RealRestart.Transition

