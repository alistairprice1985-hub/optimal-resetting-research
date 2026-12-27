import StoppedCurves
import SpreadApprox
import RegOccDomain
import ArborOrient
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}



open Short.RI.Occ
variable {w₀ w₁ w₂ : R → R} {E₀ E₁ E₂ : Obs R}

def off (z : R) (f : R → R) := pair (-z) f (fun _ => 1)

theorem offset (p : Pr L F f) (hc : CompleteUnit R) (z : R) : Pr L (off z F) f := by
  have a:=p.minus (Pr.const hc z) hc
  rw [show (fun x=>F x-z)=off z F by funext x;unfold off pair;grind,
    show (fun x=>f x-0)=f by funext x;grind] at a
  exact a

structure Patch (L z a : R) (f F g G : R → R) : Prop where
  curve : Curve L F g G
  begin₀ : F 0=f 0-z
  end₀ : F L=f L-z
  begin₁ : g 0=0
  end₁ : g L=0
  err : within L a (pair (-1) F (off z f))

theorem patch (hc : CompleteUnit R) (hl : 0≤L) (f' : Regular f) (z : R) (i : 0<a) :
    ∃ F g G,Patch L z a f F g G := by
  obtain ⟨F,g,G,x,y,u,v,m,n,t⟩:=Spread.approximate hc hl f' i
  refine ⟨_,_,_,⟨offset x hc z,y⟩,?_,?_,m,n,?_⟩
  · unfold off pair;grind
  · unfold off pair;grind
  intro h j; have :=t h j
  unfold off pair;grind

theorem revIn (i : Inside L x) : Inside L (L-x) := by
  obtain ⟨_,_⟩:=i;constructor <;>grind

theorem patchRev (hc : CompleteUnit R) (hl : 0≤L) (f' : Regular f) (z : R) (i : 0<a) :
    ∃ F g G,Patch L z a (rev L f) F g G := by
  obtain ⟨F,g,G,⟨x,y⟩,u,v,m,n,t⟩:=patch hc hl f' z i
  obtain ⟨x',y'⟩:=Spread.reverse hc x y
  refine ⟨_,_,_,⟨x',y'⟩,?_,?_,?_,?_,?_⟩
  · unfold rev;rw [show L-0=L by grind,v]
  · unfold rev;rw [show L-L=0 by grind,u]
  · rw [show L-0=L by grind,n];grind
  · rw [show L-L=0 by grind,m];grind
  intro x l
  exact t _ (revIn l)
#print axioms patchRev

end Stopped
