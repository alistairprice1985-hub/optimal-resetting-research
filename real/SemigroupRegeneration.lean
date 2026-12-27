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

namespace Splicing
variable (u₀:Splicing π ν Z Y τ σ Q R q K H a x o S T u v r)
include u₀

theorem tests : Tested (trial r π ν) (splice Z Y τ) R := by
  intro s t i j G F e w f c
  letI:=trialProbability u₀.positive π ν
  have y:=u₀.centered e w (c.sub (continuous_const (y:=f a))) (by simp) i j
  have d:=u₀.reset.op _ (sub_nonneg.mpr j)
  simp_rw [d.sub c continuous_const,d.const,mul_sub] at y
  have k:=(w.integrable (π:=trial r π ν) e u₀.measurable x).mul_const (f a)
  rw [integral_sub (w.integrableMul e u₀.measurable x c t) k,
    integral_sub (w.integrableMul e u₀.measurable x (d.continuous _ c) s) k] at y
  grind

theorem absorbed : Absorbed (trial r π ν) (splice Z Y τ) (spliceTime τ σ) H a x := by
  letI:=trialProbability u₀.positive π ν
  exact ⟨u₀.measurable,fun _ i=>u₀.tests.marginal u₀.reset (spliceInitial u₀.base.initial)
    u₀.measurable i,spliceVisits u₀.base.toAbsorbed u₀.launch.toAbsorbed⟩

theorem regular {D:ℝ→ℝ} (h:∀ t:ℝ,0≤t → (H t x).real ({a}ᶜ)=D t)
    (d:Stopped.Decay D) (m:Stopped.Lifetime D z) :
    RegularProcess (trial r π ν) (splice Z Y τ) (spliceTime τ σ) R H a x D z := by
  letI:=trialProbability u₀.positive π ν
  obtain ⟨i,y⟩:=u₀.absorbed.mean h d m
  exact ⟨⟨u₀.absorbed,spliceInitial u₀.base.initial,u₀.tests.markov u₀.reset u₀.measurable,
    u₀.absorbed.hasTail h,i,y⟩,spliceCadlag u₀.base.regular u₀.launch.regular,u₀.tests⟩

theorem realization {D:ℝ→ℝ} (h:∀ t:ℝ,0≤t → (H t x).real ({a}ᶜ)=D t)
    (d:Stopped.Decay D) (m:Stopped.Lifetime D z) (l:LocalDiffusion R r o) :
    Diffusion (trial r π ν) (splice Z Y τ) (spliceTime τ σ) R H a x D z r o := by
  letI:=trialProbability u₀.positive π ν
  exact (u₀.regular h d m).diffusion u₀.reset l

end Splicing

#print axioms Splicing.realization

end RealRestart.Transition

