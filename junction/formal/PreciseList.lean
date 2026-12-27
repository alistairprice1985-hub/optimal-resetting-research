import PreciseCross
import BarrierLink
import PrismOptima
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open BarrierCap JunctionLink
variable {f:R→R} {q:R}
variable {w₀ w₁ w₂:R→R}

theorem stationary (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (a:Listed f M q (n+1) l) (lev:∀r,0≤r → M≤f r)
    (y:∀r,0<r → f r=g.meanTable hc 0 r) :
    Roots (Stationary (g.meanTable hc)) n (l n) (fun j=>l (j+1)) := by
  apply minimaRoots hc g y _ (fun i j u v=>a.ordered u (by omega))
  intro i s
  have p:=a.contacts i (by omega)
  refine ⟨p.1,l i-1,l i+1,by grind,by grind,?_⟩
  intro x h _ _
  rw [p.2];exact lev x h

theorem between (hk:0<K) (a:Listed f M q (n+1) l)
    (v:∀r,0<r → f r=F 0 r) (h:k+2≤n)
    (band:K*l (k+2)≤t^2) :
    ∃ δ τ,0<δ ∧ δ≤t^2 ∧ Contacts (Witness.segment K F) M δ (k+1) τ ∧
      q*M≤Witness.segment K F 0 δ := by
  obtain ⟨y,i,j,b⟩:=a.gaps (k+1) (by omega)
  have p:=a.positive (i:=k) (by omega)
  have yp:=lt_trans p i
  have s:=mul_lt_mul_of_pos_left j hk
  have e (x:R) (w:0<x) : Witness.segment K F 0 (K*x)=f x:=by
    rw [segmentZero,←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul,v x w]
  refine ⟨K*y,fun i=>K*l (i+1),mul_pos hk yp,by grind,⟨?_,?_,?_⟩,by rw [e _ yp];exact b⟩
  · intro r u
    refine ⟨mul_pos hk (a.positive (by omega)),?_⟩
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hk)
    by_cases q:r=k
    · rw [q];exact le_of_lt i
    exact le_of_lt (lt_trans (a.ordered (by omega) (by omega)) i)
  · intro x z h w
    exact mul_lt_mul_of_pos_left (a.ordered (by omega) (by omega)) hk
  intro z h
  dsimp only
  rw [e _ (a.positive (by omega)),(a.contacts (z+1) (by omega)).2]

#print axioms stationary
#print axioms between

end Prism.Precision
