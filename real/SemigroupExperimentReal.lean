import SemigroupVariationReal
import SemigroupCommonPath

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

variable {g₀:Medium w u v b c d e K}

/-- A single source for launch experiments, including the experiment at
    zero reset rate. Input coordinates determine paths, lifetimes, and counts
    jointly measurably as a function of rate and time. -/
structure Experiment (l:Lengths c b d e) (𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ)
    (𝒰:ℝ→Arbor.Tree ℝ) (𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)) (M:ℝ→ℝ)
    (π:Measure Ω) (Z:ℝ→Ω→Space c b d e) (τ:Ω→ℝ) (μ:Measure E) (D:E→ℝ×Ω×E) : Prop
    extends Protocol l 𝒯 𝒰 𝒦 M π Z τ μ D where
  joint : CommonPath D Z τ
  path : ∀r:ℝ,0≤r → Diffusion μ (coupled Z τ D r) (totalTime τ D r)
    (action l (absorb (𝒯 r))) (𝒦 r) (target l) (start l) (tail (𝒯 r)) (M r) r (start l)
  statistics : ∀r:ℝ,0≤r → Dispersion μ (totalTime τ D r) M r
  counts : ∀r:ℝ,0≤r → Integrable (fun e=>(rings τ D r e:ℝ)) μ ∧
    (∫ e,(rings τ D r e:ℝ) ∂μ)=r*M r

theorem Protocol.experiment (u₀:Protocol l 𝒯 𝒰 𝒦 M π Z τ μ D)
    (p:∀r:ℝ,0≤r → TreeLaw l r W (𝒯 r) (𝒰 r) (𝒦 r))
    (k:∀r:ℝ,0≤r → (𝒰 r).back 0=M r) (nw:Network c b d e W)
    (q:Result g₀ complete M) : Experiment l 𝒯 𝒰 𝒦 M π Z τ μ D := by
  have a:=u₀.unreset.toRegularProcess
  have h (r:ℝ) (i:0≤r):Diffusion μ (coupled Z τ D r) (totalTime τ D r)
      (action l (absorb (𝒯 r))) (𝒦 r) (target l) (start l) (tail (𝒯 r)) (M r) r (start l):=by
    rcases i.eq_or_lt with b₀|b₀
    · subst r
      have g:=p 0 le_rfl
      rw [coupled,totalTime,if_neg (lt_irrefl _),if_neg (lt_irrefl _)]
      exact (a.pullback g.kernels u₀.independent.firstLaw).diffusion g.kernels
        (g.localDiffusion nw le_rfl)
    rw [coupled,totalTime,if_pos b₀,if_pos b₀]
    exact (u₀.reset r b₀).law
  refine ⟨u₀,commonPath u₀.independent.measurable a,h,
    fun r i=>(rateSignature p k nw i (h r i).toRegularProcess).dispersion q,?_⟩
  intro r i
  rcases i.eq_or_lt with b₀|b₀
  · subst r
    simp [rings]
  simp only [rings,if_pos b₀]
  exact ⟨(u₀.reset r b₀).integrable,(u₀.reset r b₀).mean⟩

#print axioms Protocol.experiment

end RealRestart.Transition

