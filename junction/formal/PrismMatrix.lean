import ArborHit
import ArborShoot
import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {m₀ m₁ : Matrix R}

theorem forward (h : Basis L s ρ m₀) (p : Short.RI.Edge ρ L s 0 F f)
    (v : Density L ρ) (hs : 0<s) :
    F L=m₀.C*F 0+m₀.S*f 0 ∧ f L=m₀.E*F 0+m₀.D*f 0 := by
  obtain ⟨U,V,j,k,l,y,z⟩ := h.shoot p.complete (F 0) (f 0)
  have q := (p.sub (j.edge p.complete)).vanish v (le_of_lt hs)
    (by unfold diff; grind) (by unfold diff; grind) (endpoint h.len)
  unfold diff at q
  grind

theorem reverse (h : Basis L s ρ m₀) (p : Short.RI.Edge (rev L ρ) L s 0 F f)
    (hc : CompleteUnit R) :
    F L=m₀.D*F 0+m₀.S*f 0 ∧ f L=m₀.C*f 0+m₀.E*F 0 := by
  have j := reverseEdge p
  rw [show rev L (rev L ρ)=ρ by funext x; unfold rev; rw [show L-(L-x)=x by grind]] at j
  obtain ⟨a,b⟩ := h.path j hc
  unfold rev at a b
  rw [show L-L=0 by grind,show L-0=L by grind] at a b
  grind

theorem revC (h : Basis L s ρ m₀) (q : Basis L s (rev L ρ) m₁)
    (hc : CompleteUnit R) : m₁.C=m₀.D ∧ m₁.S=m₀.S ∧ m₁.E=m₀.E ∧ m₁.D=m₀.C := by
  obtain ⟨U,V,k,l,z,v,y⟩ := q.first
  obtain ⟨T,G,p,w,c,t,e⟩ := q.second
  have a := reverse h (k.edge hc) hc
  have b := reverse h (p.edge hc) hc
  rw [l,z,v,y] at a
  rw [w,c,t,e] at b
  grind

theorem compose (hc : CompleteUnit R) (hs : 0<s) (l : 0≤b) (u : b+c=L)
    (v : Density c (fun t => ρ (b+t))) (p : Basis b s ρ m₀)
    (q : Basis c s (fun t => ρ (b+t)) m₁) (h : Basis L s ρ (Matrix.mk x y z t)) :
    x=m₁.C*m₀.C+m₁.S*m₀.E ∧ y=m₁.C*m₀.S+m₁.S*m₀.D := by
  have id : ∀ F f, Hom L s ρ F f → F L=m₁.C*F b+m₁.S*f b := by
    intro F f g
    have z := g.edge hc
    obtain ⟨k,r,j⟩ := z.second
    have a : Short.RI.Edge (fun t => ρ (b+t)) c s 0 (fun t => F (b+t)) (fun t => f (b+t)) :=
      ⟨hc,z.first.shift hc l (show b+c≤L by grind),_,r.shift hc l (show b+c≤L by grind),fun x h =>
        j _ ⟨by have := h.1; grind,by have := h.2; grind⟩⟩
    have d := (forward q a v hs).1
    rw [u,Semiring.add_zero] at d
    exact d
  have recover : ∀ F f, Hom L s ρ F f →
      F b=m₀.C*F 0+m₀.S*f 0 ∧ f b=m₀.E*F 0+m₀.D*f 0 := by
    intro F f e
    have bp : b≤L := by have := q.len; grind
    have j : Hom b s ρ F f := ⟨e.value.restrict bp,e.deriv.restrict bp⟩
    obtain ⟨a,g⟩ := p.path j hc
    have i := p.det hc
    have d1 := congrArg (fun t => t*F b) i
    have d2 := congrArg (fun t => t*f b) i
    rw [a,g]
    grind
  obtain ⟨U,V,k,l,z,v,y⟩ := h.first
  obtain ⟨T,G,p,w,c,t,e⟩ := h.second
  have a := id U V k
  have b := id T G p
  rw [v,(recover _ _ k).1,(recover _ _ k).2,l,z] at a
  rw [t,(recover _ _ p).1,(recover _ _ p).2,w,c] at b
  dsimp only at a b
  grind

end Prism
