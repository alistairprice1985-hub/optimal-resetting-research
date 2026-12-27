import ArborMonotone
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

variable {u : High.Block R}

structure Axis (L : R) (ρ : R → R) (s rateSlope : R) (u : High.Block R) : Prop where
  data : ∃ M : R → Matrix R, ∃ f g h j : R → R,
    (∀ t, 0<t → Basis L t ρ (M t)) ∧
    Moments.Der (fun t => (M t).C) f ∧ Moments.Der (fun t => (M t).S) g ∧
    Moments.Der (fun t => (M t).E) h ∧ Moments.Der (fun t => (M t).D) j ∧
    (M s).C=u.C.v ∧ (M s).S=u.S.v ∧ (M s).E=u.E.v ∧ (M s).D=u.D.v ∧
    f s=u.C.d ∧ g s=u.S.d ∧ h s=u.E.d ∧ j s=u.D.d ∧ s*u.S.d=rateSlope*u.S.v

theorem Axis.segment (q : Axis L ρ s a u) (hc : CompleteUnit R)
    (h : Density L ρ) (l : 0<L) (hs : 0<s) : Bridge.Segment s a u := by
  obtain ⟨M,f,g,H,j,v,p1,p2,p3,p4,c,d,e,r,m,n,t,y,z⟩ := q.data
  have u1 := ((v s hs).positive hc h l hs).2
  have u2 := upSlope p2 hs (fun t i =>
    compareS (v s hs) (v t (lt_trans hs i)) hc h l hs i)
  exact Or.inl ⟨d ▸ u1,n ▸ u2,z,touch (o:=.left) hc h l hs v p1 p2 c d m n,
    touch (o:=.right) hc h l hs v p4 p2 r d y n,touch (o:=.free) hc h l hs v p3 p1 e c t m⟩

def AxisOrPoint (L : R) (ρ : R → R) (s a : R) (u : High.Block R) :=
  (0<L ∧ Axis L ρ s a u) ∨ (L=0 ∧ a=0 ∧ u=High.empty R)

theorem AxisOrPoint.segment (q : AxisOrPoint L ρ s a u) (hc : CompleteUnit R)
    (h : Density L ρ) (hs : 0<s) : Bridge.Segment s a u := by
  rcases q with ⟨l,m⟩|⟨_,e⟩
  · exact m.segment hc h l hs
  exact Or.inr e

#print axioms Axis.segment

end Arbor
