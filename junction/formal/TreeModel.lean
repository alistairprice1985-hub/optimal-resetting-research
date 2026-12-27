import TreeEdge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}

/-- Outward derivative -m at the near end, reflection at the far end. -/
def Leaf (w : R → R) (L r a y m : R) :=
  ∃ f g, Edge w L r a f g ∧ f 0=y ∧ -g 0=m ∧ g L=0

/-- Spatial Y problem with affine source a, common value s at the restart
site and target value t. The remaining equalities are continuity and the
Kirchhoff derivative balances. -/
def Tree (w w₁ w₂ : R → R) (b c L₁ L₂ r a s t : R) :=
  ∃ f g u v, Edge w b r a f g ∧ Edge (fun z => w (b+z)) c r a u v ∧
    f 0=s ∧ u 0=f b ∧ u c=t ∧
    Leaf w₁ L₁ r a s (g 0) ∧ Leaf w₂ L₂ r a (f b) (v 0-g b)

/-- If the expected time from any point is U, then H=M-U solves this
problem, with M the initial mean. H is zero at the start, M at the
target, and H''=w(1+rH). This definition includes r=0. -/
def Mean (w w₁ w₂ : R → R) (b c L₁ L₂ r m : R) :=
  Tree w w₁ w₂ b c L₁ L₂ r 1 0 m

theorem Leaf.map (p : Leaf w L r a y m) (rel : e+r*s=q*a) :
    Leaf w L r e (s+q*y) (q*m) := by
  obtain ⟨f,g,h,i,j,k⟩ := p
  refine ⟨_,_,h.map rel,?_,?_,?_⟩ <;> simp only [move,scale] <;> grind

theorem Leaf.sub (p : Leaf w L r a y m) (d : Leaf w L r a x n) :
    Leaf w L r 0 (y-x) (m-n) := by
  obtain ⟨f,g,h,i,j,k⟩ := p
  obtain ⟨u,v,h₀,i₀,j₀,k₀⟩ := d
  refine ⟨_,_,h.sub h₀,?_,?_,?_⟩ <;> simp only [diff] <;> grind

theorem Tree.map (p : Tree w w₁ w₂ b c L₁ L₂ r a x y) (rel : e+r*s=q*a) :
    Tree w w₁ w₂ b c L₁ L₂ r e (s+q*x) (s+q*y) := by
  obtain ⟨f,g,u,v,j,k,i,l,t,d,h⟩ := p
  refine ⟨_,_,_,_,j.map rel,k.map rel,?_,?_,?_,d.map rel,?_⟩
  · unfold move; rw [i]
  · unfold move; rw [l]
  · unfold move; rw [t]
  unfold move scale
  rw [show q*v 0-q*g b=q*(v 0-g b) by grind]
  exact h.map rel

theorem Tree.sub (p : Tree w w₁ w₂ b c L₁ L₂ r a x y)
    (d : Tree w w₁ w₂ b c L₁ L₂ r a s t) :
    Tree w w₁ w₂ b c L₁ L₂ r 0 (x-s) (y-t) := by
  obtain ⟨f,g,u,v,j,k,i,l,z,p₁,p₂⟩ := p
  obtain ⟨F,G,U,V,J,H,I,A,Z,d₁,d₂⟩ := d
  refine ⟨_,_,_,_,j.sub J,k.sub H,?_,?_,?_,p₁.sub d₁,?_⟩
  · unfold diff; rw [i,I]
  · unfold diff; rw [l,A]
  · unfold diff; rw [z,Z]
  unfold diff
  rw [show v 0-V 0-(g b-G b)=v 0-g b-(V 0-G b) by grind]
  exact p₂.sub d₂

#print axioms Tree.map
#print axioms Tree.sub
end Short.Phys
