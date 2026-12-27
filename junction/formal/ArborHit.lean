import ArborMean
import ArborFactor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

theorem Hom.edge (p : Hom L s ρ F f) (hc : CompleteUnit R) :
    Short.RI.Edge ρ L s 0 F f :=
  ⟨hc,p.value,_,p.deriv,by intro; intro; grind⟩

theorem Hom.reverse (p : Hom L s (rev L ρ) F f) (hc : CompleteUnit R) :
    Short.RI.Edge ρ L s 0 (rev L F) (fun x => -rev L f x) := by
  have h := reverseEdge (p.edge hc)
  rw [show rev L (rev L ρ)=ρ by funext x; unfold rev; rw [show L-(L-x)=x by grind]] at h
  exact h.edge hc

variable {w₀ w₁ w₂ : R → R} {P Q : Arbor.Tree R}

theorem hitBack (p : Equation c b d e s (oriented b c w₀ w₁ w₂) (unit R) P Q)
    (hc : CompleteUnit R) :
    Short.RI.Tree w₀ w₁ w₂ b c d e s 0 (1-s*P.back 0) 1 := by
  have u := Hom.hit p.trunk hc
  have v := Hom.hit p.bridge hc
  have z := Hom.hit p.back hc
  have w := Hom.hit p.side hc
  have t : Short.RI.Edge w₀ b s 0 (rev b (hit s P.bridge))
      (fun x => -rev b (slope s Q.bridge) x) := Hom.reverse (ρ:=w₀) v hc
  have l : Short.RI.Edge (fun x => w₀ (b+x)) c s 0 (rev c (hit s P.trunk))
      (fun x => -rev c (slope s Q.trunk) x) :=
    Hom.reverse (ρ:=fun x => w₀ (b+x)) u hc
  obtain ⟨⟨j,k⟩,a,i,y⟩ := p.joined
  obtain ⟨r,g⟩ := p.reflecting
  have := p.target
  refine ⟨_,_,_,_,t,l,?_,?_,?_,⟨_,_,z.edge hc,rfl,?_,?_⟩,⟨_,_,w.edge hc,?_,?_,?_⟩⟩ <;>
    dsimp only [rev,hit,slope] <;> grind

theorem normalizeHit (h : Short.RI.Tree w₀ w₁ w₂ b c d e s 0 (1-s*x) 1)
    (hs : 0<s) (p : 0<1-s*x) :
    Mean w₀ w₁ w₂ b c d e s (x*(1-s*x)⁻¹) := by
  have i := Field.inv_mul_cancel (show s≠0 by grind)
  have j := Field.inv_mul_cancel (show 1-s*x≠0 by grind)
  have a := h.map (s:=-s⁻¹) (q:=s⁻¹*(1-s*x)⁻¹) (e:=1) (by grind)
  have := congrArg (fun u => s⁻¹*u) j
  have y : -s⁻¹+s⁻¹*(1-s*x)⁻¹*(1-s*x)=0 := by
    rw [Semiring.mul_assoc,j]; grind
  have z : -s⁻¹+s⁻¹*(1-s*x)⁻¹*1=x*(1-s*x)⁻¹ := by
    have := congrArg (fun u => x*(1-s*x)⁻¹*u) i
    grind
  rw [y,z] at a
  exact a

#print axioms hitBack

end Arbor
