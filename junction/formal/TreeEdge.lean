import PhysModel
import VolJump
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}

/-- An affine spatial boundary equation on an edge. -/
structure Edge (w : R → R) (L r a : R) (f g : R → R) : Prop where
  first : D f g
  second : ∃ h, D g h ∧ ∀ t, Inside L t → h t=w t*(a+r*f t)

def move (s q : R) (f : R → R) := fun x => s+q*f x
def diff (f u : R → R) := fun x => f x-u x

theorem Edge.map (p : Edge w L r a f g) (rel : b+r*s=q*a) :
    Edge w L r b (move s q f) (scale q g) := by
  obtain ⟨z,d,l⟩ := p.second
  constructor
  · apply ((D.const s).add (scaled q p.first)).eq
    intro t _
    grind
  refine ⟨_,scaled q d,?_⟩
  intro t ht
  unfold scale move
  rw [l _ ht]
  have := congrArg (fun z => w t*z) rel
  grind

theorem Edge.sub (p : Edge w L r a f g) (d : Edge w L r a u v) :
    Edge w L r 0 (diff f u) (diff g v) := by
  obtain ⟨P,i,j⟩ := p.second
  obtain ⟨Q,k,l⟩ := d.second
  refine ⟨p.first.sub d.first,_,i.sub k,?_⟩
  intro t ht
  rw [j t ht,l t ht]
  unfold diff
  grind

theorem Edge.trace (p : Edge w L r 0 f g) : Trace w L r f g := by
  obtain ⟨h,d,l⟩ := p.second
  refine ⟨p.first,h,d,?_⟩
  intro t ht
  rw [l _ ht]; grind

theorem edge (p : Trace w L r f g) : Edge w L r 0 f g := by
  obtain ⟨h,d,l⟩ := p.second
  refine ⟨p.first,h,d,?_⟩
  intro t ht
  rw [l _ ht]; grind

theorem edgeScaled (p : Trace w L r f g) (s : R) :
    Edge w L r 0 (scale s f) (scale s g) := by
  obtain ⟨h,d,l⟩ := p.second
  refine ⟨scaled _ p.first,_,scaled _ d,?_⟩
  intro t ht
  unfold scale
  rw [l _ ht]; grind

theorem Edge.shift (p : Edge w 1 r a f g) (hb : 0 ≤ b) (unit : b+c=1) :
    Edge (fun t => w (b+t)) c r a (fun t => f (b+t)) (fun t => g (b+t)) := by
  obtain ⟨_,d,e⟩ := p.second
  refine ⟨shiftD p.first hb,_,shiftD d hb,?_⟩
  intro t ht
  obtain ⟨_,_⟩ := ht
  exact e _ ⟨by grind,by grind⟩

theorem Edge.trim (p : Edge w 1 r a f g) (hb : b ≤ 1) : Edge w b r a f g := by
  obtain ⟨_,d,e⟩ := p.second
  exact ⟨p.first,_,d,fun _ ht => e _ ⟨ht.1,le_trans ht.2 hb⟩⟩

#print axioms Edge.map
end Short.Phys
