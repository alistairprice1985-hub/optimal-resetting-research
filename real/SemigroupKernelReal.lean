import SemigroupTreeKernel

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open ProbabilityTheory Prism.JunctionLink Arbor
variable {κ η:ℝ → Kernel (Space c b d e) (Space c b d e)} {l:Lengths c b d e}

theorem TreeLaw.unique (p:TreeLaw l r W T U κ) (q:TreeLaw l r W A V η) (ht:0≤t) :
    κ t=η t := by
  have y:=(p.kernels.measures t ht)
  have z:=(q.kernels.measures t ht)
  apply y.unique
  refine ⟨z.toIsMarkovKernel,?_⟩
  intro x f hf
  obtain ⟨o,rfl⟩:=covered x
  rw [z.integral _ _ hf,actionAt l q.dynamics.feller ht hf,
    actionAt l p.dynamics.feller ht hf]
  exact (p.dynamics.unique _ q.dynamics.feller _ ht _ (sampleCont l hf) o).symm

variable {w u v:ℝ→ℝ}
def lengths (g:Medium w u v b c d e K) : Lengths c b d e :=
  ⟨g.lengths.2.1,g.lengths.1,g.lengths.2.2.2.1,g.lengths.2.2.2.2⟩

/-- Probability-kernel realization of the optimized family on a compact metric tree.
    The graph and the absorbing vertex are shared by all nonnegative reset rates. -/
theorem kernelFamily (g:Medium w u v b c d e K) :
    Result g complete (physicalMean g complete) ∧
    ∃ (T:ℝ → ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:ℝ → Arbor.Tree ℝ)
      (κ:ℝ → ℝ → Kernel (Space c b d e) (Space c b d e)),∀ r:ℝ,0≤r →
      TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) (κ r) ∧
      (U r).back 0=physicalMean g complete r ∧ (∀ x,Total (T r) x ↔ x=physicalMean g complete r) := by
  obtain ⟨p,T,U,Q,f⟩:=RealRestart.semigroup g
  have y (r:ℝ): ∃ κ:ℝ → Kernel (Space c b d e) (Space c b d e),
      0≤r → TreeLaw (lengths g) r (oriented b c w u v) (T r) (U r) κ := by
    by_cases i:0≤r
    · obtain ⟨κ,v⟩:=realization (lengths g) (f r i).1
      exact ⟨κ,fun _=>v⟩
    exact ⟨fun _=>0,fun h=>False.elim (i h)⟩
  exact ⟨p,T,U,fun r=>Classical.choose (y r),fun r i=>
    ⟨Classical.choose_spec (y r) i,(f r i).2.2.2⟩⟩

#print axioms TreeLaw.unique
#print axioms kernelFamily

end RealRestart.Transition

