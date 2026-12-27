import VolTrace
import VolProfile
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
variable {m n : R} {P T V W : R → Jet R}

/-- Path solution normalized at the reset site, with both reflecting arms
eliminated via their admittances r*m and r*n. The second coordinate starts
at the junction. -/
structure Jump (w : R → R) (b c r m n : R) (f g u v : R → R) : Prop where
  left : Trace w b r f g
  right : Trace (fun t => w (b+t)) c r u v
  initial : f 0=1
  slope : g 0=r*m
  join : u 0=f b
  flux : v 0=g b+r*n*f b

theorem Jump.unique {F G U V : R → R}
    (hc : CompleteUnit R) (p : Transfer 1 w C S) (q : Transfer c (fun t => w (b+t)) A B)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (e : Jump w b c r m n f g u v) (d : Jump w b c r m n F G U V) :
    u c=U c := by
  have k := e.left.agree hc (p.restrict (show b ≤ 1 by grind)) hr d.left
    (e.initial.trans d.initial.symm) (e.slope.trans d.slope.symm) (endpoint hb)
  exact (e.right.agree hc q hr d.right
    (by rw [e.join,d.join,k.1]) (by rw [e.flux,d.flux,k.1,k.2])
    (endpoint (le_of_lt hl))).1

theorem jumpExists (p : Transfer 1 w C S) (q : Transfer c (fun t => w (b+t)) A B)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r) (m n : R) :
    ∃ f g u v, Jump w b c r m n f g u v ∧
      u c=C r 1+r*m*S r 1+r*n*(C r b+r*m*S r b)*B r c := by
  obtain ⟨d,e,j,l,i,k,x,y⟩ := p.traces hr
  obtain ⟨_,h,_,z,_,a,_,s⟩ := q.traces hr
  let F := lin (C r) (r*m) (S r)
  have t := j.lin l (r*m)
  have w2 := (t.shift hb unit).lin z (r*n*F b)
  refine ⟨_,_,_,_,⟨t.restrict (by grind),w2,?_,?_,?_,?_⟩,?_⟩
  · unfold lin; rw [i,k]; grind
  · unfold lin; rw [x,y]; grind
  · simp only [lin]; rw [a,show b+0=b by grind]; grind
  · simp only [F,lin]; rw [s,show b+0=b by grind]; grind
  simp only [F,lin]
  rw [unit]

theorem Matches.target (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (p : Transfer 1 w C S) (q : Transfer c (fun t => w (b+t)) A B)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r) (X Y : R → Jet R)
    (e : Jump w b c r (X r).v (Y r).v f g u v) :
    u c=1+r*val (profile P T V W X Y) r := by
  obtain ⟨_,_,_,_,j,t⟩ := jumpExists p q hb hl unit hr (X r).v (Y r).v
  rw [e.unique hc p q hb hl unit hr j,t]
  obtain ⟨a,s,l,o⟩ := z.identify r hr
  simp only [val,profile,YLow.mean,YLow.interval,junction,add,times,rate]
  rw [a,s,l,o]
  grind

#print axioms jumpExists
#print axioms Matches.target
end Short.Vol
