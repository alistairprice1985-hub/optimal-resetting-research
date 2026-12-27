import BoundaryLocal
import DepthLocal
import DepthLift
import RobustNested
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

def Ready (mode : Design R) (hc : CompleteUnit R) (b c K L₁ L₂ : R) (m : Nat) :=
  ∃ w v : R→R,mode.accepts w ∧ mode.accepts v ∧ ∃g:Medium flat w v b c L₁ L₂ K,
    ∃ qs:List R, qs.length=m ∧ qs.Nodup ∧
    (∀a,Global (physicalMean g hc) a ↔ a∈qs) ∧ Nondegenerate (physicalMean g hc) qs ∧
    ∀δ:R,Visible (2*m) δ → Robust.Selected m (1+δ) (physicalMean g hc)

theorem grid (hc : CompleteUnit R) (bp : 0<b) (pB : 0<B) (pt : 0<t) (px : 0<x)
    (dim : n=2*m) (pos : 1≤m) (time : 10^44*t*(n:R)^2=1) (area : 2*t≤(n:R)*(y-x))
    (select : ∀ qs : List R,qs.length=m → (∀r∈qs,x<r ∧ r<y) →
      ExactDeep mode hc b c L₁ L₂ K B t x y qs) : Boundary.Ready mode hc b c K L₁ L₂ m:=by
  obtain ⟨d,pd,tick,len⟩:=spacing (by omega) pt area
  have r (a) (h:a∈mesh x d m) : x<a ∧ a<y :=by
    obtain ⟨i,l,rfl⟩:=meshIff.mp h
    exact inside pd len (by omega)
  have el (i) (h:i<m) : pick x d i∈mesh x d m :=meshIff.mpr ⟨_,h,rfl⟩
  have nd:=distinct x pd m
  obtain ⟨w,v,a₁,a₂,g,e,h,z,A⟩:=Boundary.convert hc bp pB pt px (select _ (meshLen x d m) r) nd r
  refine ⟨w,v,a₁,a₂,g,mesh x d m,meshLen x d m,nd,e,A,?_⟩
  intro δ price
  rw [←dim] at price
  refine ⟨pick x d,fun i l=>(e _).mpr (el i l),?_⟩
  intro i j l p
  obtain ⟨k,s⟩:=separate pd x l
  have u:=el i (by omega)
  have ia:=((h _ ((e _).mpr u).1).2).mpr u
  refine ⟨lt_trans k s,crest x d i,k,s,raised pd bp pB pt ia price time tick
    (by rw [meshLen,dim]) ?_ z (lt_trans (r _ u).1 k) (lt_trans s (r _ (el j p)).2)⟩
  intro a ha
  obtain ⟨i',_,rfl⟩:=meshIff.mp ha
  exact apart pd x i i'
#print axioms grid
end Boundary

end Optical.Taper
