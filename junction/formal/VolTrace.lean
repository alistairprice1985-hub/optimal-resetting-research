import VolExist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {b c r L x : R} {w f g u v : R → R}
variable {C S A B : R → R → R}

structure Trace (w : R → R) (L r : R) (f g : R → R) : Prop where
  first : D f g
  second : ∃ h, D g h ∧ ∀ t, Inside L t → h t=r*w t*f t

theorem Transfer.traces (p : Transfer L w C S) (hr : 0 ≤ r) :
    ∃ u v, Trace w L r (C r) u ∧ Trace w L r (S r) v ∧
      C r 0=1 ∧ S r 0=0 ∧ u 0=0 ∧ v 0=1 := by
  obtain ⟨u,h,d,e,a,b,o⟩ := p.cos r hr
  obtain ⟨v,k,j,l,m,n,z⟩ := p.sin r hr
  exact ⟨u,v,⟨d,h,e,o⟩,⟨j,k,l,z⟩,a,m,b,n⟩

theorem Trace.wronskian (hc : CompleteUnit R) (p : Trace w L r f g)
    (q : Trace w L r u v) (hx : Inside L x) :
    f x*v x-g x*u x=f 0*v 0-g 0*u 0 := by
  obtain ⟨h,d,e⟩ := p.second
  obtain ⟨k,j,l⟩ := q.second
  apply sameD hc ((p.first.mul j).sub (d.mul q.first)) (D.const _) rfl _ x hx
  intro t ht
  rw [e t ht,l t ht]
  grind

theorem Trace.agree (hc : CompleteUnit R) (t : Transfer L w C S) (hr : 0 ≤ r)
    (p : Trace w L r f g) (q : Trace w L r u v)
    (z : f 0=u 0) (j : g 0=v 0) (hx : Inside L x) : f x=u x ∧ g x=v x := by
  obtain ⟨m,n,d,e,a,b,i,l⟩ := t.traces hr
  have w1 := d.wronskian hc e hx
  have w2 := p.wronskian hc d hx
  have w3 := p.wronskian hc e hx
  have w4 := q.wronskian hc d hx
  have w5 := q.wronskian hc e hx
  grind

theorem Trace.restrict (p : Trace w L r f g) (h : b ≤ L) : Trace w b r f g := by
  obtain ⟨_,d,e⟩ := p.second
  exact ⟨p.first,_,d,fun _ t => e _ ⟨t.1,le_trans t.2 h⟩⟩

theorem Trace.shift (p : Trace w L r f g) (hb : 0 ≤ b) (unit : b+c=L) :
    Trace (fun t => w (b+t)) c r (fun t => f (b+t)) (fun t => g (b+t)) := by
  obtain ⟨_,d,e⟩ := p.second
  refine ⟨shiftD p.first hb,_,shiftD d hb,?_⟩
  intro t ht
  obtain ⟨_,_⟩ := ht
  exact e _ ⟨by grind,by grind⟩

theorem Trace.lin (p : Trace w L r f g) (q : Trace w L r u v) (a : R) :
    Trace w L r (Vol.lin f a u) (Vol.lin g a v) := by
  obtain ⟨h,d,e⟩ := p.second
  obtain ⟨k,j,l⟩ := q.second
  refine ⟨p.first.add (scaled a q.first),_,d.add (scaled a j),?_⟩
  intro t ht
  unfold scale Vol.lin
  rw [e t ht,l t ht]
  grind

theorem Transfer.restrict (p : Transfer L w C S) (h : b ≤ L) :
    Transfer b w C S := by
  have lift {U : R → R → R} {a m : R} (z : Solution L w a m U) : Solution b w a m U := by
    intro r hr
    obtain ⟨g,k,d,e,l,j,t⟩ := z r hr
    exact ⟨g,k,d,e,l,j,fun _ ht => t _ ⟨ht.1,le_trans ht.2 h⟩⟩
  exact ⟨⟨p.speed.regular,fun _ t => p.speed.floor _ ⟨t.1,le_trans t.2 h⟩⟩,
    lift p.cos,lift p.sin⟩

#print axioms Trace.agree
end Short.Vol
