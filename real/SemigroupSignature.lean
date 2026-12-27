import SemigroupMomentRadius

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

/-- The law of the duration at one rate records the mean curve at all
    higher rates. It also records nearby lower rates via exponential moments. -/
structure RateSignature (π:Measure Ω) (τ:Ω→ℝ) (M:ℝ→ℝ) (r:ℝ) : Prop where
  positive : 0≤r
  means : ∀s:ℝ,0≤s → 0≤M s
  measurable : Measurable τ
  nonneg : ∀ω,0≤τ ω
  integrable : Integrable τ π
  mean : (∫ ω,τ ω ∂π)=M r
  forward : ∀s:ℝ,0<s → hittingTransform π τ s=(1+s*M (r+s))⁻¹
  backward : ∀s:ℝ,0<s → s≤r → MomentRadius π τ s (M (r-s))

namespace RateSignature
variable {M:ℝ→ℝ} (p:RateSignature π τ M r)
include p

theorem compareHigher (k:0<s) :
    M r≤M (r+s) ↔ hittingTransform π τ s≤(1+s*M r)⁻¹ := by
  have h:=p.means _ p.positive
  have g:=p.means _ (add_nonneg p.positive k.le)
  rw [p.forward s k,inv_le_inv₀
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg k.le g))
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg k.le h))]
  exact (mul_le_mul_iff_right₀ k).symm.trans (by grind)

theorem tieHigher (k:0<s) :
    M (r+s)=M r ↔ hittingTransform π τ s=(1+s*M r)⁻¹ := by
  rw [p.forward s k,inv_inj]
  exact ⟨fun h=>by rw [h],fun j=>mul_left_cancel₀ k.ne' (add_left_cancel j)⟩

/-- On the side of smaller rates, a divergent exponential moment means
    the lower rate is worse whenever the comparison is below its pole. -/
theorem compareLower (k:0<s) (u:s≤r) (y:s*M r<1) :
    M r≤M (r-s) ↔
      (Integrable (fun ω=>Real.exp (s*τ ω)) π →
        (1-s*M r)⁻¹≤∫ ω,Real.exp (s*τ ω) ∂π) := by
  have b:=p.backward s k u
  by_cases h:s*M (r-s)<1
  · rw [imp_iff_right (b.finite.mpr h),b.value h,inv_le_inv₀ (sub_pos.mpr y) (sub_pos.mpr h)]
    exact (mul_le_mul_iff_right₀ k).symm.trans (by grind)
  have m:¬Integrable (fun ω=>Real.exp (s*τ ω)) π:=fun g=>h (b.finite.mp g)
  have z:M r≤M (r-s):=(mul_le_mul_iff_right₀ k).mp (y.le.trans (not_lt.mp h))
  simp [m,z]

end RateSignature
#print axioms RateSignature.compareLower

end RealRestart.Transition

