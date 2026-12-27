import SemigroupRareTree
import SemigroupDiffusion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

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

def DiffusionModel (Q:ℝ→(Space c b d e→ℝ)→Space c b d e→ℝ)
    (κ:ℝ → Kernel (Space c b d e) (Space c b d e)) (a x:Space c b d e) (S:ℝ→ℝ) (z r:ℝ)
    (o:Space c b d e) :=
  ∃ μ:Observations c b d e,∃ Y:ℝ→Records (Space c b d e)→Space c b d e,
    Diffusion (μ:Measure _) Y (delay a x) Q κ a x S z r o

theorem TreeLaw.diffusionPath (p:TreeLaw l r W T U κ) (nw:Network c b d e W)
    (rr:0≤r) (o:Spot c b d e) :
    DiffusionModel (action l (absorb T)) κ (target l) (embed o) (life T o)
      (o.get U) r (start l) := by
  obtain ⟨μ,Y,g⟩:=p.regularPath nw rr o
  exact ⟨μ,Y,g.diffusion p.kernels (p.localDiffusion nw rr)⟩

/-- All rates and all starting points. Exact first passage for a càdlàg
    strong Markov process. In the absence of resetting paths are a.s.
    continuous. At positive rates every jump a.s. arrives at the launch site. -/
theorem diffusions (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e)),∀ r:ℝ,0≤r →
      TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
      (U r).back 0=physicalMean g complete r ∧
      (∀ o:Spot c b d e, DiffusionModel (action (lengths g) (absorb (T r)))
        (κ r) (target (lengths g)) (embed o) (life (T r) o) (o.get (U r)) r (start (lengths g))) ∧
      DiffusionModel (action (lengths g) (absorb (T r))) (κ r) (target (lengths g))
        (start (lengths g)) (tail (T r)) (physicalMean g complete r) r (start (lengths g)) := by
  obtain ⟨p,T,U,κ,h⟩:=cadlagProcesses g
  refine ⟨p,T,U,κ,?_⟩
  intro r i
  obtain ⟨z,y,_,μ,Y,j⟩:=h r i
  exact ⟨z,y,z.diffusionPath (networkOf g) i,μ,Y,
    j.diffusion z.kernels (z.localDiffusion (networkOf g) i)⟩

#print axioms TreeLaw.diffusionPath
#print axioms diffusions

end RealRestart.Transition

