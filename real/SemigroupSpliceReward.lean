import SemigroupExponentialReward
import SemigroupCapped
import SemigroupSpliceTests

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

theorem continuations {V:Λ→ℝ} (j:Integrable τ π) (k:Integrable V ν) (r:ℝ) :
    (∫ z,1+r*τ z.1*V z.2 ∂π.prod ν)=1+r*(∫ ω,τ ω ∂π)*(∫ η,V η ∂ν) := by
  rw [integral_add (integrable_const _) ((j.const_mul r).mul_prod k),
    integral_const,probReal_univ,one_smul,integral_prod_mul (fun ω=>r*τ ω) V,integral_const_mul]

theorem prizeExp (r:ℝ) (τ:Ω→ℝ) (σ:Λ→ℝ) (b:ℝ) (w:Ω×Λ) :
    moment r (spliceTime τ σ (b,w))=prize r (τ w.1) (moment r (σ w.2)) b := by
  simp only [moment,spliceTime,prize]
  split
  · rw [mul_add,Real.exp_add]
  rfl

theorem prizeTruncated (i:0<r) (τ:Ω→ℝ) (σ:Λ→ℝ) (n:ℕ) (b:ℝ) (w:Ω×Λ) :
    truncatedMoment r n (spliceTime τ σ (b,w))≤
      prize r (τ w.1) (truncatedMoment r n (σ w.2)) b := by
  unfold truncatedMoment
  rw [prizeExp]
  unfold prize
  split
  · rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    exact min_le_min le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_pos i (ringPositive _)).le))
  exact min_le_left _ _

theorem rewardCap (i:0<r) (h:∀ω,0≤τ ω) (j:Integrable τ π) (n:ℕ)
    (k:Integrable (fun η=>truncatedMoment r n (σ η)) ν)
    (l:Integrable (fun z=>truncatedMoment r n (spliceTime τ σ z)) (trial r π ν)) :
    (∫ z,truncatedMoment r n (spliceTime τ σ z) ∂trial r π ν)≤
      1+r*(∫ ω,τ ω ∂π)*(∫ η,truncatedMoment r n (σ η) ∂ν) := by
  letI:=isProbabilityMeasure_expMeasure i
  unfold trial at l ⊢
  rw [integral_prod_symm _ l,←continuations j k]
  apply integral_mono_ae l.integral_prod_right
    ((integrable_const _).add ((j.const_mul r).mul_prod k))
  filter_upwards [l.prod_left_ae] with w p
  simp only [Pi.add_apply]
  rw [←prizeAverage i (h w.1)]
  exact integral_mono p (prizeIntegrable i _ _) (fun b=>prizeTruncated i _ _ _ b w)

theorem rewardExact (i:0<r) (h:∀ω,0≤τ ω) (j:Integrable τ π)
    (k:Integrable (fun η=>moment r (σ η)) ν)
    (l:Integrable (fun z=>moment r (spliceTime τ σ z)) (trial r π ν)) :
    (∫ z,moment r (spliceTime τ σ z) ∂trial r π ν)=
      1+r*(∫ ω,τ ω ∂π)*(∫ η,moment r (σ η) ∂ν) := by
  letI:=isProbabilityMeasure_expMeasure i
  unfold trial at l ⊢
  rw [integral_prod_symm _ l,←continuations j k]
  apply integral_congr_ae
  filter_upwards with w
  simp_rw [prizeExp,prizeAverage i (h w.1)]

#print axioms rewardCap
#print axioms rewardExact

end RealRestart.Transition

