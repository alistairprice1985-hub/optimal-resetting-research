import SemigroupHitLaplace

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

theorem transform {D:ℝ→ℝ} (h:∀ t:ℝ,0≤t → (H t x).real ({a}ᶜ)=D t)
    (d:Stopped.Decay D) (m:Stopped.Lifetime D z) :
    r*z=(1+r*v)*(1-hittingTransform π τ r) := by
  have g:=u₀.regular h d m
  have t:=g.integrable
  have e:=g.expectation
  rw [g.toAbsorbed.first] at t e
  have j:=u₀.launch.integrable
  have y:=u₀.launch.expectation
  rw [u₀.launch.toAbsorbed.first] at j y
  rw [←e,←y]
  exact spliceExpectation u₀.positive u₀.base.toAbsorbed.measurable u₀.base.toAbsorbed.nonneg j t

end Splicing

theorem Splicing.launchTransform (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) :
    hittingTransform π τ r=(1+r*v)⁻¹ ∧ failureRate r π τ=r*v/(1+r*v) := by
  have g:=p.transform w c y
  have h:=p.base.toAbsorbed
  have d:=successChance (π:=π) p.positive h.measurable h.nonneg
  have a:0≤v:=y.1 _ _ .start
  have k:0<1+r*v:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.positive.le a)
  constructor
  · rw [←one_div,eq_div_iff k.ne']
    grind
  rw [eq_div_iff k.ne']
  grind

#print axioms Splicing.launchTransform

end RealRestart.Transition

