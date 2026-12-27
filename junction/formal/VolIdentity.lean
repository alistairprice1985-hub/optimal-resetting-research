import VolODE
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L r a b c : R} {w f g h u : R → R} {U V : R → R → R}

theorem Solution.first (hc : CompleteUnit R) (s : Speed L w)
    (p : Solution L w a b U) (hr : 0 ≤ r) :
    ∃ g h, D (U r) g ∧ D g h ∧ U r 0=a ∧ g 0=b ∧
    ∀ x, Inside L x → g x=b+r*I (wt w (U r)) x ∧ h x=r*w x*U r x := by
  obtain ⟨G,H,d,e,z,j,t⟩ := p r hr
  obtain ⟨_,dw⟩ := s.regular
  obtain ⟨i,k⟩ := ftc hc (show Regular (wt w (U r)) from ⟨_,dw.mul d⟩)
  refine ⟨G,H,d,e,z,j,?_⟩
  intro x hx
  refine ⟨?_,t x hx⟩
  apply sameD hc e ((D.const b).add (scaled r k)) _ _ x hx
  · unfold scale; rw [j,i]; grind
  intro y hy
  rw [t y hy]
  unfold scale wt
  grind

theorem Pair.unique {k : Kernel L} {A B : R → R → R}
    (hc : CompleteUnit R) (p : Pair k U V) (q : Pair k A B)
    (hr : 0 ≤ r) {x : R} (hx : Inside L x) : U r x=A r x ∧ V r x=B r x := by
  have a := p.cos.represent hc p.cos hx r hr
  have b := q.cos.represent hc q.cos hx r hr
  have c := p.sin.represent hc p.cos hx r hr
  have d := q.sin.represent hc q.cos hx r hr
  exact ⟨le_antisymm (a.2 _ b.1) (b.2 _ a.1),le_antisymm (c.2 _ d.1) (d.2 _ c.1)⟩

theorem Transfer.unique {A B : R → R → R}
    (hc : CompleteUnit R) (hl : 0 < L) (p : Transfer L w U V) (q : Transfer L w A B)
    (hr : 0 ≤ r) {x : R} (hx : Inside L x) : U r x=A r x ∧ V r x=B r x :=
  (p.pair hc hl).unique hc (q.pair hc hl) hr hx

#print axioms Solution.first
#print axioms Transfer.unique
end Short.Vol
