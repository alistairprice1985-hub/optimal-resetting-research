import PhysVariation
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

noncomputable def resolve (p : Fund w L r) : Test R :=
  ⟨p.Y x,p.Z x,p.dy x d.complete d.speed.regular⟩

theorem derivative (p : Fund w L r) (t : R) (h : Inside L t) :
    p.Z x t + r*(d.tail (d.resolve x p)).val t = (d.tail x).val t := by
  have q := delta d.complete ((p.dz x d.complete d.speed.regular).add
    (scaled r (d.tailD (d.resolve x p)))) (d.tailD x) h.1 h.2 (by
      intro v l u
      unfold scale
      rw [p.eqn x d.complete v ⟨le_trans h.1 l,u⟩]
      change r*w v*p.Y x v-w v*x.val v+r*(-(w v*p.Y x v))= -(w v*x.val v)
      grind)
  unfold scale at q
  rw [p.endZ,d.tailR,d.tailR] at q
  grind

theorem solve (p : Fund w L r) (t : R) (h : Inside L t) :
    (d.resolve x p).val t+r*(d.green (d.resolve x p)).val t=(d.green x).val t := by
  apply sameD d.complete ((p.dy x d.complete d.speed.regular).add
      (scaled r (d.greenD (d.resolve x p)))) (d.greenD x) _ _ t h
  · unfold scale
    rw [d.greenL,d.greenL,p.yz x d.complete d.speed.regular]
    grind
  exact d.derivative x p

theorem linear {z : Test R}
    (e : ∀ t, Inside L t → x.val t+r*y.val t=z.val t) (v : Test R) :
    d.A x v+r*d.A y v=d.A z v := by
  have hc := d.complete
  have reg := d.speed.regular
  apply sameD hc ((jd hc reg x v).add (scaled r (jd hc reg y v))) (jd hc reg z v)
    _ _ L ⟨le_of_lt d.len,le_refl _⟩
  · unfold scale
    rw [jzero hc reg,jzero hc reg,jzero hc reg]
    grind
  intro t ht
  unfold mult scale
  rw [←e t ht]
  grind

theorem weak (p : Fund w L r) :
    d.A (d.resolve x p) y+r*d.B (d.resolve x p) y=d.B x y := by
  rw [←d.greenA,←d.greenA]
  exact d.linear _ _ (d.solve x p) _

#print axioms solve
#print axioms weak
end Segment
end Short.Phys
