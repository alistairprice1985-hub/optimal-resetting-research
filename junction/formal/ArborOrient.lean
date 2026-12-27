import ArborReverse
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

theorem homogeneousEdge (h : Short.RI.Edge ρ L s 0 F f) : Hom L s ρ F f := by
  obtain ⟨q,p,e⟩ := h.second
  have t : Reg L (fun x => s*ρ x*F x) := p.ok.agree (by intro x i; rw [e x i]; grind)
  refine ⟨h.first,p.eq h.complete t ?_⟩
  intro x i; rw [e x i]; grind

theorem reverseEdge (h : Short.RI.Edge ρ L s 0 F f) :
    Hom L s (rev L ρ) (rev L F) (fun x => -rev L f x) := by
  have v := homogeneousEdge h
  have k := (primitiveRev v.deriv h.complete).scale h.complete (-1)
  rw [show (fun x => -1*rev L f x)=(fun x => -rev L f x) by funext x; grind,
    show (fun x => -1* -rev L (fun x => s*ρ x*F x) x)=
      (fun x => s*rev L ρ x*rev L F x) by funext x; unfold rev; grind] at k
  exact ⟨primitiveRev h.first h.complete,k⟩

theorem revDensity (h : Density L ρ) : Density L (rev L ρ) := by
  refine ⟨regRev h.variation,?_⟩
  intro x i
  obtain ⟨a,b⟩ := i
  exact h.floor _ ⟨show 0≤L-x by grind,by grind⟩

def oriented (b c : R) (w u v : R → R) : Arbor.Tree R :=
  ⟨rev c (fun x => w (b+x)),rev b w,u,v⟩

variable {w₀ u₁ u₂ : R → R} {m : Matrix R}

theorem graph (h : Density 1 w₀) (hb : 0≤b) (l : 0<c) (j : b+c=1)
    (p : Density d u₁) (q : Density e u₂) (a : 0≤d) (z : 0≤e) :
    Network c b d e (oriented b c w₀ u₁ u₂) := by
  have b1 : b≤1 := by grind
  exact ⟨⟨le_of_lt l,hb,a,z⟩,revDensity (regSuffix h hb j),
    revDensity ⟨h.variation.restrict b1,fun x i => h.floor x ⟨i.1,le_trans i.2 b1⟩⟩,p,q⟩

theorem Basis.reverse (p : Basis L s (rev L ρ) m)
    (h : Short.RI.Edge ρ L s 0 F f) :
    F L=m.D*F 0+m.S*f 0 ∧ f L=m.C*f 0+m.E*F 0 := by
  obtain ⟨a,b⟩ := p.path (reverseEdge h) h.complete
  unfold rev at *
  rw [show L-L=0 by grind,show L-0=L by grind] at a b
  grind

theorem Basis.leaf (p : Basis L s ρ m) (hc : CompleteUnit R)
    (h : Leaf ρ L s 0 a b) : b=load m*a := by
  obtain ⟨F,f,w,g,y,z⟩ := h
  have k := p.neumann (homogeneousEdge w) hc z
  rw [←y,←g,k]; unfold load; grind

#print axioms Basis.reverse

end Arbor
