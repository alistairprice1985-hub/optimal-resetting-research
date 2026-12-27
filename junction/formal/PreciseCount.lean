import PreciseFinish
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

/-- A dyadic precision budget p and frequency budget j suffice for the entire
    list. The additional cost i occurs only in the long-arm regime. -/
theorem upper (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K)
    (choice:Geometry K d e D i) (u:Size K D p j)
    (ep:0<ε) (em:ε≤1) (h:1≤2^p*ε)
    (v:Result g hc f) (a:Listed f M (1+ε) n l) (lev:∀r,0≤r → M≤f r) :
    (n:R)≤price R i p j := by
  obtain ⟨metric⟩:=Bridge.metric hc
  letI : Euclidean R:=metric
  by_cases z:n≤2
  · have c:=natCast_le_natCast_of_le (R:=R) _ _ z
    rw [show ((2:Nat):R)=2 from Semiring.natCast_eq_ofNat 2] at c
    exact le_trans c (costs (R:=R) i p j).1
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨mp,m,y⟩:=heated hc g (fun _ p=>(v.spatial _ (le_of_lt p) _).mpr rfl) a (by omega)
  have w : 14 < 2^(p+3+1)*ε := by rw [show p+3+1=p+4 by omega,Semiring.pow_add];grind
  have l : Wide l (n+1) (p+4) := BarrierCap.spread hc a y mp ep em w
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩:=build hc (g.solved hc)
  exact assemble model hc g.bound choice u (stationary hc g a lev v.positive) v.positive mp h a l
#print axioms upper

end Prism.Precision
