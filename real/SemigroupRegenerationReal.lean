import SemigroupRegeneration
import SemigroupTreeRenewal
import SemigroupDiffusionReal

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

/-- Two independent experiments and a rate-r exponential variable. The
    spliced path realizes the reset process from any initial site. -/
def RegenerativeModel (l:Lengths c b d e) (r:ℝ)
    (T A:ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ) (U V:Arbor.Tree ℝ)
    (κ κ₀:ℝ→Kernel (Space c b d e) (Space c b d e)) (o:Spot c b d e) :=
  ∃ (μ ν:Observations c b d e) (Z Y:ℝ→Records (Space c b d e)→Space c b d e),
   let τ:=delay (target l) (embed o)
   let σ:=delay (target l) (start l)
   let M:=trial r (μ:Measure _) (ν:Measure _)
   Diffusion (μ:Measure _) Z τ (action l (absorb T)) κ
     (target l) (embed o) (life T o) (o.get U) 0 (start l) ∧
   Diffusion (ν:Measure _) Y σ (action l (absorb A)) κ₀
     (target l) (start l) (tail A) (V.back 0) r (start l) ∧
   IsProbabilityMeasure M ∧
   Diffusion M (splice Z Y τ) (spliceTime τ σ) (action l (absorb A)) κ₀
     (target l) (embed o) (life A o) (o.get V) r (start l)

theorem TreeLaw.regenerative (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (rr:0<r) (o:Spot c b d e) :
    RegenerativeModel l r T A U V κ κ₀ o := by
  obtain ⟨μ,Z,h⟩:=p.diffusionPath nw le_rfl o
  obtain ⟨ν,Y,g⟩:=p₁.regularStart nw rr.le
  have q:=p₁.localDiffusion nw rr.le
  have d:=p₁.dynamics.survival o
  have y:=(p₁.dynamics.total o _).mpr rfl
  have j:Splicing (μ:Measure _) (ν:Measure _) Z Y (delay (target l) (embed o))
      (delay (target l) (start l)) (action l (absorb T)) (action l (absorb A))
      (outsideMass κ l) κ κ₀ (target l) (embed o) (start l) (life T o) (tail A)
      (o.get U) (V.back 0) r:=
    ⟨h.toRegularProcess,g,p.kernels,p₁.kernels,p.pair p₁ nw rr.le,fun _ _ _=>rfl,rr⟩
  exact ⟨μ,ν,Z,Y,h,g.diffusion p₁.kernels q,trialProbability rr _ _,
    j.realization (p₁.survival o) d.1 y q⟩

theorem regenerative (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e)),∀ r:ℝ,0≤r →
      TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
      (U r).back 0=physicalMean g complete r ∧
      (∀ o:Spot c b d e,DiffusionModel (action (lengths g) (absorb (T r)))
        (κ r) (target (lengths g)) (embed o) (life (T r) o) (o.get (U r)) r (start (lengths g))) ∧
      (0<r → ∀o:Spot c b d e,RegenerativeModel (lengths g) r (T 0) (T r)
        (U 0) (U r) (κ 0) (κ r) o) := by
  obtain ⟨p,T,U,κ,h⟩:=diffusions g
  refine ⟨p,T,U,κ,?_⟩
  intro r i
  obtain ⟨z,y,d,_⟩:=h r i
  exact ⟨z,y,d,fun j=>(h 0 le_rfl).1.regenerative z (networkOf g) j⟩

#print axioms TreeLaw.regenerative
#print axioms regenerative

end RealRestart.Transition

