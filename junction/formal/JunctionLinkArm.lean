import PrismOptima
import RegGlue
import RegOccExpected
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
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

/-- The scalar response of a reflecting edge on the full rate axis.
    The two leaf conditions include the no-reset problem. -/
structure EndData (L : R) (w : R → R) (X : R → Jet R) : Prop where
  curve : Curve X
  nn : ∀ r,0≤r → 0≤(X r).v
  basal : ∀ x,Leaf w L 0 1 x (X 0).v
  leaf : ∀ r,0≤r → ∀ x,Leaf w L r 0 x (r*(X r).v*x)
  flux : ∀ r,0≤r → ∀ y,Leaf w L r 0 0 y → y=0

theorem pointLeaf (hc : CompleteUnit R) (ρ : R → R) (r a x : R) :
    Leaf ρ 0 r a x 0 := by
  refine ⟨fun _ => x,fun _ => 0,⟨hc,Pr.const hc x,fun _ => ρ 0*(a+r*x),?_,?_⟩,rfl,by grind,rfl⟩
  · apply (Pr.affine hc 0 0 _).change
    intro z hz
    rw [le_antisymm hz.2 hz.1]; grind
  intro z hz; rw [le_antisymm hz.2 hz.1]

theorem arm (hc : CompleteUnit R) (l : 0≤L) (q : Density L ρ)
    (u : ∀ x,Inside L x → ρ x≤K) : ∃ X,EndData L ρ X := by
  by_cases e : L=0
  · subst L
    refine ⟨fun _ => High.zeroJ R,⟨D.const 0,D.const 0⟩,fun _ _ => le_refl _,
      fun x => pointLeaf hc ρ 0 1 x,?_,?_⟩
    · intro r _ x
      rw [show r*(High.zeroJ R).v*x=0 by unfold High.zeroJ; dsimp; grind]
      exact pointLeaf hc ρ _ _ _
    rintro r _ y ⟨_,_,_,_,a,b⟩; grind
  have p : Short.RI.Segment ρ L K := ⟨hc,by grind,q,u⟩
  obtain ⟨d⟩ := solverExists p
  refine ⟨d.model.X,d.model.smooth,fun _ h => (d.model.response.tail _ h).nn,
    ?_,fun _ h x => d.leaf h x,fun _ h _ z => Solver.noFlux p h z⟩
  intro x
  have j : (d.model.X 0).v=p.mass := d.atZero
  rw [j]; exact leafZero _ _

#print axioms arm
end JunctionLink

end Prism
