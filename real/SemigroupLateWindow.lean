import SemigroupClockIntegral
import SemigroupHistoryPayoff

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

namespace RestartPair
variable (p:RestartPair Q R q r a o) (i:0<r) (p₀:Kernels Q K a) (p₁:Kernels R H a)
  (h:AliveMass K q a) (m:∀t,Measurable (Z t)) (e:Continuous F) (w:Uses G s F)
  (c:Continuous f)
include p i p₀ p₁ h m e w c

theorem lateFubini (j:s≤t) :
    (∫ b in Ioi s,∫ ω,F (bundle Z ω)*late Q R q o s t f b (Z s ω) ∂π ∂expMeasure r)=
    ∫ ω,∫ b in Ioi s,F (bundle Z ω)*late Q R q o s t f b (Z s ω) ∂expMeasure r ∂π := by
  letI:=isProbabilityMeasure_expMeasure i
  obtain ⟨M,d⟩:=isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨N,g⟩:=isCompact_univ.exists_bound_of_continuousOn e.continuousOn
  apply integral_integral_swap
  apply (integrable_const (N*M)).mono'
  · exact (((w.measurable e m a).comp measurable_snd).mul
      ((p.lateMeasurable h c j).comp (measurable_fst.prodMk ((m _).comp measurable_snd)))).aestronglyMeasurable
  filter_upwards with z
  dsimp only [Function.uncurry]
  rw [norm_mul]
  exact mul_le_mul (g _ (mem_univ _))
    (p.lateBound p₀ p₁ c (fun x=>d _ (mem_univ x)) j _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (g _ (mem_univ (bundle Z z.2))))

theorem lateWindow (z:f a=0) (k:0≤s) (j:s≤t) :
    (∫ b in Ioi s,∫ ω,F (bundle Z ω)*late Q R q o s t f b (Z s ω) ∂π ∂expMeasure r)=
    Real.exp (-r*s)*∫ ω,F (bundle Z ω)*R (t-s) f (Z s ω) ∂π := by
  rw [p.lateFubini i p₀ p₁ h m e w c j,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [integral_const_mul,p.clockIntegral i p₀ p₁ h c z k j]
  grind

end RestartPair

#print axioms RestartPair.lateWindow

end RealRestart.Transition

