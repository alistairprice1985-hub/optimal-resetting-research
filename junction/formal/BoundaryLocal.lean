import BoundaryRange
import DepthQuadratic
import DepthMesh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Boundary
open Depth
variable {qs : List R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R}

def Exact (mode : Design R) (hc : CompleteUnit R) (b c K L₁ L₂ B t x y : R) (qs : List R) :=
  ∃ w v : R→R,mode.accepts w ∧ mode.accepts v ∧ ∃g:Medium flat w v b c L₁ L₂ K,
    (∀a,Global (physicalMean g hc) a ↔ a∈qs) ∧
    (∀r,0≤r → B≤b*physicalMean g hc r ∧ (B=b*physicalMean g hc r ↔ r∈qs)) ∧
    Control b B t x y qs (physicalMean g hc) ∧
    Nondegenerate (physicalMean g hc) qs

theorem convert (hc : CompleteUnit R) (pb : 0<b) (pB : 0<B) (pt : 0<t) (px : 0<x)
    (p : ExactDeep mode hc b c L₁ L₂ K B t x y qs)
    (nd : qs.Nodup) (inside : ∀r∈qs,x<r ∧ r<y) : Boundary.Exact mode hc b c K L₁ L₂ B t x y qs:=by
  obtain ⟨w,v,i,j,g,e,h,z⟩:=p
  obtain ⟨F,u,eq⟩:=(canonical hc g).smooth
  refine ⟨w,v,i,j,g,e,h,z,F,u,eq,?_⟩
  intro a l
  have ha:=inside a l
  exact curv hc pb pB pt px ha.1 ha.2 nd l ((h a ((e a).mpr l).1).2.mpr l) z u.diff u.twice eq

#print axioms convert
end Boundary
end Optical.Taper
