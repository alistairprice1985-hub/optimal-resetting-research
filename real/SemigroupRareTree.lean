import SemigroupWeakAct
import SemigroupPlaneBump
import SemigroupJumpLaw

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

open Short.RI Short.Vol
variable {F G D : Arbor.Tree ℝ} {m n j α z:ℝ}

variable {P:ℝ×ℝ→ℝ}

def nearConstant (P:ℝ×ℝ→ℝ) (z:ℝ) : Set (Space c b d e) :=
  Subtype.val ⁻¹' interior {x|P x=z}

theorem nearIff (x:Space c b d e) : x∈nearConstant P z ↔ P =ᶠ[𝓝 x.val] fun _=>z :=
  mem_interior_iff_mem_nhds

theorem nearOpen : IsOpen (nearConstant (c:=c) (b:=b) (d:=d) (e:=e) P z) :=
  isOpen_interior.preimage continuous_subtype_val

theorem TreeLaw.rareTree (p:TreeLaw l r W T U κ) (nw:Network c b d e W)
    (rr:0≤r) (g:FlatGraph c b d e (restrictEdges c b P)) (q:∀x,0≤P x)
    (y:r*P (start l).val=0) :
    Rare (action l (absorb T)) (nearConstant P 0) (nearConstant P 1) := by
  let F:=restrictEdges c b P
  have h:CGraph c b d e F:=g.graph
  have n:Each c b d e F:=posOf (fun o=>by rw [show F=restrictEdges c b P from rfl,planeAt];exact q _)
  have a (x:Space c b d e):graphValue F x=P x.val:=by
    obtain ⟨o,rfl⟩:=covered x
    rw [graphValueAt l h]
    exact planeAt _ _
  refine ⟨graphValue F,graphContinuous l h,fun x=>by rw [a];exact q _,
    fun x v=>by rw [a,((nearIff x).mp v).eq_of_nhds],?_⟩
  intro ε i
  obtain ⟨δ,j,w⟩:=weakUpper p nw rr (g.shape l) n y g.zeroCost (fun o=>(secondAt F o).le) i
  refine ⟨δ,j,?_⟩
  intro t k m x v
  obtain ⟨o,rfl⟩:=covered x
  have u:P =ᶠ[𝓝 (coords o)] fun _=>0:=(nearIff _).mp v
  have b₀:=w t k m o
  rw [planeAt,u.eq_of_nhds,planeCostAt o u] at b₀
  rw [actionRead l p.dynamics.feller k.le h]
  exact b₀.trans (by grind)

theorem TreeLaw.localDiffusion [HasContDiffBump ℝ] (p:TreeLaw l r W T U κ)
    (nw:Network c b d e W) (rr:0≤r) :
    LocalDiffusion (action l (absorb T)) r (start l) := by
  intro x y i z
  obtain ⟨P,g,n,u,v,k⟩:=planeBump x.val y.val (fun w=>i (Subtype.ext w)) c b d e
  refine ⟨_,_,nearOpen,nearOpen,(nearIff _).mpr v,(nearIff _).mpr u,p.rareTree nw rr g n ?_⟩
  rcases rr.eq_or_lt with h|h
  · rw [←h,zero_mul]
  have m:(start l).val∈corners c b d e:=by simp [start,embed,coords,corners]
  rw [k _ m (fun e=>z ⟨h,(Subtype.ext e).symm⟩),mul_zero]

#print axioms TreeLaw.localDiffusion

end RealRestart.Transition

