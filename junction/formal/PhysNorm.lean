import PhysPair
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

theorem partialLe (ha : Inside L a) : dot w a L x x ≤ d.A x x := by
  have t := (inner d.complete d.speed.regular (le_refl 0) ha.1
    (fun t l h => d.nn t ⟨l,le_trans h ha.2⟩)).nonneg x
  unfold dot at t
  rw [jzero d.complete d.speed.regular] at t
  unfold dot A
  grind

theorem tailBound (ha : Inside L a) : ((d.tail x).val a)^2 ≤ d.A x x*d.mass := by
  have t := inner d.complete d.speed.regular ha.1 ha.2
    (fun t l h => d.nn t ⟨le_trans ha.1 l,h⟩)
  have q := YLow.product (t.nonneg x) (t.nonneg one) (d.partialLe x ha) (d.partialLe one ha)
  rw [d.oneA] at q
  exact le_trans (t.cs x one) q

theorem bounded : d.B x x ≤ (L*d.mass)*d.A x x := by
  have e := jd d.complete (regularC 1) (d.tail x) (d.tail x)
  have q := sandwich d.complete e (le_refl 0) (le_of_lt d.len) (r:=0)
    (t:=d.A x x*d.mass) (by
      intro t lo hi
      have := d.tailBound x ⟨lo,hi⟩
      have := sq_nonneg (a:=(d.tail x).val t)
      unfold mult
      grind)
  rw [jzero d.complete (regularC 1)] at q
  unfold B
  grind

#print axioms bounded
end Segment
end Short.Phys
