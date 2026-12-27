import SemigroupTreeCriterion
import SemigroupRegularize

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

def RegularModel (Q:ℝ→(Space c b d e→ℝ)→Space c b d e→ℝ)
    (κ:ℝ → Kernel (Space c b d e) (Space c b d e)) (a x:Space c b d e) (S:ℝ→ℝ) (z:ℝ) :=
  ∃ μ:Observations c b d e,∃ Y:ℝ→Records (Space c b d e)→Space c b d e,
    RegularProcess (μ:Measure _) Y (delay a x) Q κ a x S z

theorem TreeLaw.regularPath (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r)
    (o:Spot c b d e) :
    RegularModel (action l (absorb T)) κ (target l) (embed o) (life T o) (o.get U) := by
  have d:=p.dynamics.survival o
  have y:=(p.dynamics.total o _).mpr rfl
  obtain ⟨μ,g⟩:=pathMeasure p.kernels (embed o)
  have j:TailLaw (action l (absorb T)) κ (target l) (embed o) μ (life T o) :=
    ⟨⟨p.kernels,g⟩,p.survival o,fun _ i _ h=>rightTail d.2 i h,fun _ h=>smallMass d.1 y h⟩
  obtain ⟨H,h⟩:=p.criterion nw rr
  obtain ⟨Z,k,_⟩:=regularize j.tested p.kernels h (j.paths d.1 y)
  exact ⟨μ,Z,k⟩

theorem TreeLaw.regularStart (p:TreeLaw l r W T U κ) (nw:Network c b d e W) (rr:0≤r) :
    RegularModel (action l (absorb T)) κ (target l) (start l) (tail T) (U.back 0) := by
  let o:Spot c b d e:=.back 0 ⟨le_rfl,l.d₀⟩
  have y:life T o=tail T:=by
    funext t
    rw [life,if_pos (show o.active from trivial)]
    rfl
  rw [←y]
  exact p.regularPath nw rr o

theorem networkOf (g:Medium w u v b c d e K) :
    Network c b d e (oriented b c w u v) := by
  obtain ⟨i,j,k⟩:=g.floor
  obtain ⟨a,l,t,m,n⟩:=g.lengths
  exact graph i a l t j k m n

/-- Simultaneously for all reset rates, càdlàg Markov paths with the specified
    generator, absorbing state, survival law and first-visit expectation. -/
theorem cadlagProcesses (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e)),∀ r:ℝ,0≤r →
      TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
      (U r).back 0=physicalMean g complete r ∧
      (∀ o:Spot c b d e, RegularModel (action (lengths g) (absorb (T r)))
        (κ r) (target (lengths g)) (embed o) (life (T r) o) (o.get (U r))) ∧
      RegularModel (action (lengths g) (absorb (T r))) (κ r) (target (lengths g))
        (start (lengths g)) (tail (T r)) (physicalMean g complete r) := by
  obtain ⟨p,T,U,κ,h⟩:=kernelFamily g
  refine ⟨p,T,U,κ,?_⟩
  intro r i
  obtain ⟨z,y,_⟩:=h r i
  refine ⟨z,y,z.regularPath (networkOf g) i,?_⟩
  rw [←y]
  exact z.regularStart (networkOf g) i

#print axioms TreeLaw.regularPath
#print axioms cadlagProcesses

end RealRestart.Transition

