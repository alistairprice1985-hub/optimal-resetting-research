import ArborRobin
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

variable {U V W H : Tree R}

structure Network (c b d e : R) (W : Tree R) : Prop where
  lengths : 0≤c ∧ 0≤b ∧ 0≤d ∧ 0≤e
  trunk : Density c W.trunk
  bridge : Density b W.bridge
  back : Density d W.back
  side : Density e W.side

structure RegTree (c b d e : R) (U : Tree R) : Prop where
  trunk : Reg c U.trunk
  bridge : Reg b U.bridge
  back : Reg d U.back
  side : Reg e U.side

structure Equation (c b d e s : R) (W U V H : Tree R) : Prop where
  trunk : Poisson c s W.trunk U.trunk V.trunk H.trunk
  bridge : Poisson b s W.bridge U.bridge V.bridge H.bridge
  back : Poisson d s W.back U.back V.back H.back
  side : Poisson e s W.side U.side V.side H.side
  joined : Joined c b V H
  target : V.trunk 0=0
  reflecting : H.back d=0 ∧ H.side e=0

theorem Equation.reg (h : Equation c b d e s W U V H) (hc : CompleteUnit R) :
    RegTree c b d e V :=
  ⟨h.trunk.position.reg hc,h.bridge.position.reg hc,h.back.position.reg hc,h.side.position.reg hc⟩

theorem Equation.pos (h : Equation c b d e s W U V H) (hc : CompleteUnit R)
    (hs : 0<s) (n : Each c b d e U) : Each c b d e V :=
  tree hc ⟨h.joined,by rw [h.target]; exact le_refl _,
    fun _ => by rw [h.reflecting.1]; exact le_refl _,
    fun _ => by rw [h.reflecting.2]; exact le_refl _⟩ (h.trunk.base hs n.1)
    (h.bridge.base hs n.2.1) (h.back.base hs n.2.2.1) (h.side.base hs n.2.2.2)

theorem Network.solve (p : Network c b d e W) (hc : CompleteUnit R)
    (hs : 0≤s) (h : RegTree c b d e U) :
    ∃ V H, Equation c b d e s W U V H := by
  obtain ⟨c0,b0,d0,e0⟩ := p.lengths
  obtain ⟨a1,l1,z1,t1⟩ := robin hc d0 p.back hs h.back (le_refl _) 0
  obtain ⟨a2,l2,z2,t2⟩ := robin hc e0 p.side hs h.side (le_refl _) 0
  obtain ⟨a3,l3,z3,t3⟩ := robin hc b0 p.bridge hs h.bridge z1 l1
  obtain ⟨_,_,_,t4⟩ := robin hc c0 p.trunk hs h.trunk
    (show 0≤a3+a2 by grind) (l3+l2)
  obtain ⟨C,c',p4,w4,_,y4⟩ := t4 0
  obtain ⟨B,b',p3,w3,x3,y3⟩ := t3 (C c)
  obtain ⟨D,d',p1,w1,x1,y1⟩ := t1 (B b)
  obtain ⟨E,e',p2,w2,x2,y2⟩ := t2 (C c)
  exact ⟨⟨C,B,D,E⟩,⟨c',b',d',e'⟩,p4,p3,p1,p2,
    ⟨⟨w3.symm,w2.symm⟩,w1.symm,by dsimp; grind,by dsimp; grind⟩,w4,
    by dsimp; grind,by dsimp; grind⟩

#print axioms Network.solve

end Arbor
