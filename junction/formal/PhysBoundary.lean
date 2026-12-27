import PhysResolve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

namespace Segment
variable (d : Segment w L K) (x y : Test R)

/-- Physical solution with value one at the point of attachment and
zero derivative at the outer reflecting endpoint. -/
structure Reflect (w : R → R) (L r : R) (x : Test R) (u v : R → R) : Prop where
  first : D x.val u
  second : D u v
  ode : ∀ t, Inside L t → v t=r*w t*x.val t
  start : x.val 0=1
  stop : u L=0

theorem slope (e : Reflect w L r x u v) (t : R) (ht : Inside L t) :
    u t= -r*(d.tail x).val t := by
  have h := delta d.complete e.second (scaled (-r) (d.tailD x)) ht.1 ht.2 (by
    intro z l h
    unfold scale
    rw [e.ode z ⟨le_trans ht.1 l,h⟩]
    grind)
  unfold scale at h
  rw [d.tailR,e.stop] at h
  grind

theorem flux (e : Reflect w L r x u v) : -u 0=r*d.A one x := by
  have h := d.slope x e 0 ⟨le_refl _,le_of_lt d.len⟩
  rw [d.tailL,jsym w x one] at h
  unfold A
  grind

theorem weakBoundary (e : Reflect w L r x u v) : d.A x y+r*d.B x y=d.A one y := by
  rw [←d.greenA]
  apply d.linear
  intro t h
  apply sameD d.complete (e.first.add (scaled r (d.greenD x))) (D.const 1) _ _ t h
  · unfold scale
    rw [e.start,d.greenL]
    grind
  intro z hz
  unfold scale
  rw [d.slope x e z hz]
  grind

noncomputable def value (r : R) (x : Test R) : Test R :=
  ⟨fun t => 1-r*x.val t,minus (regularC 1) (prod (regularC r) x.property)⟩

theorem reflect (p : Fund w L r) :
    Reflect w L r (value r (d.resolve one p)) (scale (-r) (p.Z one))
      (scale (-r) (p.DZ one)) := by
  have hc := d.complete
  have reg := d.speed.regular
  constructor
  · apply ((D.const 1).sub (scaled r (p.dy one hc reg))).eq
    intro t _
    unfold scale
    grind
  · exact scaled (-r) (p.dz one hc reg)
  · intro t ht
    unfold scale
    rw [p.eqn one hc t ht]
    change -r*(r*w t*p.Y one t-w t*1)=r*w t*(1-r*p.Y one t)
    grind
  · change 1-r*p.Y one 0=1
    rw [p.yz one hc reg]; grind
  · unfold scale
    rw [p.endZ]; grind

#print axioms reflect
#print axioms flux
end Segment
end Short.Phys
