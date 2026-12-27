import SemigroupAllSitesReplay
import SemigroupSharedClock
import SemigroupResetDelays

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open MeasureTheory ProbabilityTheory Prism.JunctionLink Arbor
variable {κ:ℝ → Kernel (Space c b d e) (Space c b d e)} {l:Lengths c b d e}
variable {w u v:ℝ→ℝ}

open Filter Topology
variable {H J : Arbor.Tree ℝ} {f:Space c b d e→ℝ}

variable {κ₀:ℝ→Kernel (Space c b d e) (Space c b d e)}
variable {g:Space c b d e→ℝ}

variable {Ω E:Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {π:Measure Ω} [IsProbabilityMeasure π] {μ:Measure E} [IsProbabilityMeasure μ]
variable {Z:ℝ→Ω→Space c b d e} {τ:Ω→ℝ} {D:E→ℝ×Ω×E}

variable {𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ} {𝒰:ℝ→Arbor.Tree ℝ}
variable {𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)} {M:ℝ→ℝ}

/-- From an arbitrary initial state one independent zero-rate attempt
    precedes the repeated launch-site experiment. -/
def SiteExperiment (l:Lengths c b d e) (𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ)
    (𝒰:ℝ→Arbor.Tree ℝ) (𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)) (M:ℝ→ℝ)
    (Z:ℝ→Ω→Space c b d e) (τ:Ω→ℝ) (μ:Measure E) (D:E→ℝ×Ω×E) (o:Spot c b d e) :=
  ∃ (ν:Observations c b d e) (Y:ℝ→Records (Space c b d e)→Space c b d e),
    let σ:=delay (target l) (embed o)
    Diffusion (ν:Measure (Records (Space c b d e))) Y σ (action l (absorb (𝒯 0))) (𝒦 0)
      (target l) (embed o) (life (𝒯 0) o) (o.get (𝒰 0)) 0 (start l) ∧
    ∀ r:ℝ,0<r →
      let A:=replay Z τ (atRate D r)
      let α:=replayTime τ (atRate D r)
      IsProbabilityMeasure (trial r (ν:Measure (Records (Space c b d e))) μ) ∧
      Diffusion (trial r (ν:Measure (Records (Space c b d e))) μ) (splice Y A σ) (spliceTime σ α)
        (action l (absorb (𝒯 r))) (𝒦 r) (target l) (embed o) (life (𝒯 r) o)
        (o.get (𝒰 r)) r (start l) ∧
      r*o.get (𝒰 r)=(1+r*M r)*(1-hittingTransform (ν:Measure (Records (Space c b d e))) σ r)

/-- Every positive rate uses the same unit exponentials and the same
    sequence of no-reset paths. -/
structure Protocol (l:Lengths c b d e) (𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ)
    (𝒰:ℝ→Arbor.Tree ℝ) (𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)) (M:ℝ→ℝ)
    (π:Measure Ω) (Z:ℝ→Ω→Space c b d e) (τ:Ω→ℝ) (μ:Measure E) (D:E→ℝ×Ω×E) : Prop where
  independent : IndependentAttempts 1 π μ D
  common : ∀ᵐ e ∂μ,JointTrace D τ e
  unreset : Diffusion π Z τ (action l (absorb (𝒯 0))) (𝒦 0)
    (target l) (start l) (tail (𝒯 0)) (M 0) 0 (start l)
  reset : ∀ r:ℝ,0<r → FullReplay r π Z τ μ (atRate D r) (action l (absorb (𝒯 r))) (𝒦 r)
    (target l) (start l) (tail (𝒯 r)) (M r)
  sites : ∀ o:Spot c b d e, SiteExperiment l 𝒯 𝒰 𝒦 M Z τ μ D o

theorem protocol (p:∀r:ℝ,0≤r → TreeLaw l r W (𝒯 r) (𝒰 r) (𝒦 r))
    (k:∀r:ℝ,0≤r → (𝒰 r).back 0=M r)
    (nw:Network c b d e W)
    (g:RegularProcess π Z τ (action l (absorb (𝒯 0))) (𝒦 0)
      (target l) (start l) (tail (𝒯 0)) ((𝒰 0).back 0))
    (j:IndependentAttempts 1 π μ D) :
    Protocol l 𝒯 𝒰 𝒦 M π Z τ μ D := by
  have p₀:=p 0 le_rfl
  have b:=g.toAbsorbed
  have v (r:ℝ) (i:0<r):=p₀.replayAtStart (p r i.le) nw i g j
  refine ⟨j,j.joint b.measurable b.nonneg,?_,?_,?_⟩
  · rw [←k 0 le_rfl]
    exact g.diffusion p₀.kernels (p₀.localDiffusion nw le_rfl)
  · intro r i
    rw [←k r i.le]
    exact v r i
  intro o
  obtain ⟨ν,Y,y⟩:=p₀.diffusionPath nw le_rfl o
  refine ⟨ν,Y,y,?_⟩
  intro r i
  refine ⟨trialProbability i _ _,?_⟩
  rw [←k r i.le]
  exact p₀.fromSite (p r i.le) nw i o y.toRegularProcess (v r i).law.toRegularProcess

#print axioms protocol

end RealRestart.Transition

