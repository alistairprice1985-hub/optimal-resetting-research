import RegShift
import RegModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {q : R}

/-- Integrated equation, valid even at a discontinuity of the speed.
Both the function and its spatial derivative are primitives. -/
structure Edge (w : R → R) (L r a : R) (f g : R → R) : Prop where
  complete : CompleteUnit R
  first : Pr L f g
  second : ∃ h, Pr L g h ∧ ∀ t, Inside L t → h t=w t*(a+r*f t)

def move (s q : R) (f : R → R) := fun x => s+q*f x
def diff (f u : R → R) := fun x => f x-u x

theorem Edge.map (p : Edge w L r a f g) (rel : b+r*s=q*a) :
    Edge w L r b (move s q f) (scale q g) := by
  obtain ⟨z,d,l⟩ := p.second
  have hc := p.complete
  refine ⟨hc,?_,_,d.scale hc q,?_⟩
  · apply ((Pr.const hc s).plus (p.first.scale hc q) hc).eq hc (p.first.ok.scale q)
    intro t _
    grind
  intro t ht
  unfold move
  rw [l _ ht]
  have := congrArg (fun z => w t*z) rel
  grind

theorem Edge.sub (p : Edge w L r a f g) (d : Edge w L r a u v) :
    Edge w L r 0 (diff f u) (diff g v) := by
  obtain ⟨P,i,j⟩ := p.second
  obtain ⟨Q,k,l⟩ := d.second
  refine ⟨p.complete,p.first.minus d.first p.complete,_,i.minus k p.complete,?_⟩
  intro t ht
  rw [j t ht,l t ht]
  unfold diff
  grind

theorem Edge.add (p : Edge w L r a f g) (d : Edge w L r 0 u v) (q : R) :
    Edge w L r a (fun t => f t+q*u t) (fun t => g t+q*v t) := by
  obtain ⟨P,i,j⟩ := p.second
  obtain ⟨Q,k,l⟩ := d.second
  have hc := p.complete
  refine ⟨hc,p.first.plus (d.first.scale hc q) hc,_,i.plus (k.scale hc q) hc,?_⟩
  intro t ht
  rw [j t ht,l t ht]
  grind

theorem Edge.shift (p : Edge w 1 r a f g) (hb : 0 ≤ b) (unit : b+c=1) :
    Edge (fun t => w (b+t)) c r a (fun t => f (b+t)) (fun t => g (b+t)) := by
  obtain ⟨_,d,e⟩ := p.second
  have h : b+c ≤ 1 := by grind
  exact ⟨p.complete,p.first.shift p.complete hb h,_,d.shift p.complete hb h,
    fun t ht => e _ ⟨by have := ht.1; grind,by have := ht.2; grind⟩⟩

theorem Edge.trim (p : Edge w 1 r a f g) (hb : b ≤ 1) : Edge w b r a f g := by
  obtain ⟨_,d,e⟩ := p.second
  exact ⟨p.complete,p.first.restrict hb,_,d.restrict hb,
    fun _ ht => e _ ⟨ht.1,le_trans ht.2 hb⟩⟩

/-- Conservation of the Wronskian, including across speed jumps. -/
theorem Edge.wronskian (p : Edge w L r 0 f g) (d : Edge w L r 0 u v)
    (hx : Inside L x) : f x*v x-u x*g x=f 0*v 0-u 0*g 0 := by
  obtain ⟨P,i,j⟩ := p.second
  obtain ⟨Q,k,l⟩ := d.second
  have hc := p.complete
  have h := ((p.first.product k hc).minus (d.first.product i hc) hc).eq hc
    (regularC 0) (by
      intro t ht
      unfold flux
      rw [j t ht,l t ht]
      grind)
  have z := h.eqn x hx
  rw [zeroPrim hc hx] at z
  grind

#print axioms Edge.wronskian

end Short.RI
