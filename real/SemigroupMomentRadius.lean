import SemigroupTailTransfer
import SemigroupSpliceReward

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

/-- The moment generating function at the increment r, on the higher-rate
    clock σ. Its finiteness threshold uses only the lower-rate mean u. -/
structure MomentRadius (ν:Measure Λ) (σ:Λ→ℝ) (r u:ℝ) : Prop where
  finite : Integrable (fun η=>Real.exp (r*σ η)) ν ↔ r*u<1
  value : r*u<1 → (∫ η,Real.exp (r*σ η) ∂ν)=(1-r*u)⁻¹

namespace Splicing
variable (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v)
include p w c y

theorem finiteMoment (h:r*u<1) : Integrable (fun η=>moment r (σ η)) ν := by
  letI:=trialProbability p.positive π ν
  have d:=p.regular w c y
  have j:=p.base.integrable
  have a₀:=p.base.expectation
  rw [p.base.toAbsorbed.first] at j a₀
  apply integrableByCaps (z:=1/(1-r*u))
    ((momentMeasurable r).comp p.launch.toAbsorbed.measurable) (fun _=>(Real.exp_pos _).le)
  intro n
  have k:=rewardCap p.positive p.base.toAbsorbed.nonneg j n
    (truncatedIntegrable r n p.launch.toAbsorbed.measurable (π:=ν))
    (truncatedIntegrable r n d.toAbsorbed.measurable (π:=trial r π ν))
  rw [d.law.equalIntegral p.launch.law (truncatedMeasurable r n),a₀] at k
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  change (∫ η,truncatedMoment r n (σ η) ∂ν)*(1-r*u)≤1
  grind

theorem actualMoment (h:Integrable (fun η=>moment r (σ η)) ν) :
    r*u<1 ∧ (∫ η,moment r (σ η) ∂ν)=(1-r*u)⁻¹ := by
  letI:=trialProbability p.positive π ν
  have d:=p.regular w c y
  have j:=p.base.integrable
  have a₀:=p.base.expectation
  rw [p.base.toAbsorbed.first] at j a₀
  have k:=rewardExact p.positive p.base.toAbsorbed.nonneg j h
    (p.launch.law.transferIntegral d.law (momentMeasurable r) h)
  rw [d.law.equalIntegral p.launch.law (momentMeasurable r),a₀] at k
  have b:0≤(∫ η,moment r (σ η) ∂ν):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  have u₀:r*u<1:=by
    by_contra! a
    have v:=le_mul_of_one_le_left b a
    grind
  refine ⟨u₀,?_⟩
  rw [←one_div,eq_div_iff (sub_pos.mpr u₀).ne']
  grind

theorem radius : MomentRadius ν σ r u :=
  ⟨⟨fun h=>(p.actualMoment w c y h).1,p.finiteMoment w c y⟩,
    fun h=>(p.actualMoment w c y (p.finiteMoment w c y h)).2⟩

end Splicing

#print axioms Splicing.radius

end RealRestart.Transition

