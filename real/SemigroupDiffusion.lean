import SemigroupStopping
import SemigroupJumpLaw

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

/-- A strong Markov realization in the uncompleted natural filtration.
    Every jump is a restart at the prescribed point. Zero rate yields
    a continuous-path process. -/
structure Diffusion (π:Measure Ω) (Y:ℝ→Ω→X) (τ:Ω→ℝ)
    (Q:ℝ→(X→ℝ)→X→ℝ) (K:ℝ→Kernel X X) (a x:X) (S:ℝ→ℝ) (z r:ℝ) (o:X) : Prop
    extends RegularProcess π Y τ Q K a x S z where
  strong : StrongMarkov π Y K
  hitting : hittingAfter Y {a} 0=fun ω=>(τ ω:WithTop ℝ)
  stopped : IsStoppingTime (pastFiltration coordinates) (hittingAfter Y {a} 0)
  restarts : ∀ᵐ ω ∂π,ResetJumps r o (fun t=>Y t ω)
  continuous : r=0 → ∀ᵐ ω ∂π,ContinuousOn (fun t=>Y t ω) (Set.Ici 0)

theorem RegularProcess.diffusion {r:ℝ} {o:X} (g:RegularProcess π Y τ Q K a x S z)
    (p:Kernels Q K a) (l:LocalDiffusion Q r o) :
    Diffusion π Y τ Q K a x S z r o := by
  have y:=jumps g.tests p g.coordinates g.regular l
  refine ⟨g,g.strongMarkov p,g.toAbsorbed.mathlibHit,g.toAbsorbed.stopTime,y,?_⟩
  intro h
  subst r
  filter_upwards [y] with ω w
  exact w.continuous (g.regular ω)

#print axioms RegularProcess.diffusion

end RealRestart.Transition

