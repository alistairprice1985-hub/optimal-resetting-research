import SemigroupPaths
import SemigroupKernelReal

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

theorem rightTail {S:ℝ→ℝ} (g:∀ L,EdgeC L S) (i:0≤t) (h:x<S t) :
    ∃ u:ℝ,t<u ∧ x<S u := by
  obtain ⟨δ,p,f⟩:=g (t+1) t ⟨i,by grind⟩ _ (half_pos (sub_pos.mpr h))
  have d:=f (t+min δ 1) ⟨by grind,by grind⟩ (by grind) (by grind)
  exact ⟨_,by grind,show x<S (t+min δ 1) from by grind⟩

abbrev Observations (c b d e:ℝ) := ProbabilityMeasure (Records (Space c b d e))

def Model (κ:ℝ → Kernel (Space c b d e) (Space c b d e)) (a x:Space c b d e)
    (S:ℝ→ℝ) (z:ℝ) :=
  ∃ μ:Observations c b d e, Paths (μ:Measure _) (trajectory a x) (delay a x) κ a x S z

theorem TreeLaw.path (p:TreeLaw l r W T U κ) (o:Spot c b d e) :
    Model κ (target l) (embed o) (life T o) (o.get U) := by
  have d:=p.dynamics.survival o
  have y:=(p.dynamics.total o _).mpr rfl
  obtain ⟨μ,g⟩:=pathMeasure p.kernels (embed o)
  have j:TailLaw (action l (absorb T)) κ (target l) (embed o) μ (life T o) :=
    ⟨⟨p.kernels,g⟩,p.survival o,fun _ i _ h=>rightTail d.2 i h,fun _ h=>smallMass d.1 y h⟩
  exact ⟨μ,j.paths d.1 y⟩

theorem TreeLaw.atStart (p:TreeLaw l r W T U κ) :
    Model κ (target l) (start l) (tail T) (U.back 0) := by
  let o:Spot c b d e:=.back 0 ⟨le_rfl,l.d₀⟩
  have y:life T o=tail T:=by
    funext t
    rw [life,if_pos (show o.active from trivial)]
    rfl
  rw [←y]
  exact p.path o

/-- An actual family of absorbing Markov processes. The natural-filtration
    Markov identity holds for all past events and all Borel future events.
    At every site the first-hitting time is finite, attained and integrable.
    At the reset site its expectation gives the optimized mean curve. -/
theorem processes (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e)),∀ r:ℝ,0≤r →
      TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
      (U r).back 0=physicalMean g complete r ∧
      (∀ o:Spot c b d e, Model (κ r) (target (lengths g)) (embed o)
        (life (T r) o) (o.get (U r))) ∧
      Model (κ r) (target (lengths g)) (start (lengths g)) (tail (T r))
        (physicalMean g complete r) := by
  obtain ⟨p,T,U,κ,h⟩:=kernelFamily g
  refine ⟨p,T,U,κ,?_⟩
  intro r i
  obtain ⟨z,y,_⟩:=h r i
  refine ⟨z,y,z.path,?_⟩
  rw [←y]
  exact z.atStart

#print axioms TreeLaw.path
#print axioms processes

end RealRestart.Transition

