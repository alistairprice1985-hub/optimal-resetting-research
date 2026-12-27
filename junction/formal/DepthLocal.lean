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
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Depth
variable {qs : List R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R}

def Exact (hc : CompleteUnit R) (b c K L₁ L₂ B t x y : R) (qs : List R) :=
  ∃ w v : R→R,Bern.Polynomial w ∧ Bern.Polynomial v ∧ ∃g:Medium flat w v b c L₁ L₂ K,
    (∀a,Global (physicalMean g hc) a ↔ a∈qs) ∧
    (∀r,0≤r → B≤b*physicalMean g hc r ∧ (B=b*physicalMean g hc r ↔ r∈qs)) ∧
    Control b B t x y qs (physicalMean g hc) ∧
    Nondegenerate (physicalMean g hc) qs

theorem convert (hc : CompleteUnit R) (pb : 0<b) (pB : 0<B) (pt : 0<t) (px : 0<x)
    (p : PolynomialArms.ExactDeep hc b c L₁ L₂ K B t x y qs)
    (nd : qs.Nodup) (inside : ∀r∈qs,x<r ∧ r<y) : Exact hc b c K L₁ L₂ B t x y qs:=by
  obtain ⟨w,v,i,j,g,e,h,z⟩:=p
  obtain ⟨F,u,eq⟩:=(canonical hc g).smooth
  refine ⟨w,v,i,j,g,e,h,z,F,u,eq,?_⟩
  intro a l
  have ha:=inside a l
  exact curv hc pb pB pt px ha.1 ha.2 nd l ((h a ((e a).mpr l).1).2.mpr l) z u.diff u.twice eq

theorem spacing (i : 0<n) (l : 0<t) (v : 2*t≤(n:R)*(y-x)) :
    ∃ d:R,0<d ∧ (n:R)^2*d=t ∧ (n:R)*d≤y-x:=by
  have p:=natCast_lt_natCast_of_lt (R:=R) _ _ i
  rw [Semiring.natCast_zero] at p
  have q : 0<(n:R)^2:=by have :=mul_pos p p;grind
  let d:=((n:R)^2)⁻¹*t
  have h : (n:R)^2*d=t:=by
    unfold d
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  refine ⟨d,mul_pos (inv_pos_iff.mpr q) l,h,(mul_le_mul_iff_of_pos_left p).mp ?_⟩
  grind
#print axioms convert
#print axioms spacing
end Depth

end Optical.Taper
