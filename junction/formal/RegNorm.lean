import RegPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}
namespace Segment
variable (d : Segment w L K) (x y : Test L)

theorem partialLe (ha : Inside L a) : dot w a L x x ≤ d.A x x := by
  have t := (inner d.complete d.speed.variation (le_refl 0) ha.1 ha.2
    (fun t l h => d.nn t ⟨l,le_trans h ha.2⟩)).nonneg x
  unfold dot at t
  rw [jzero d.complete d.speed.variation (le_of_lt d.len)] at t
  unfold dot A
  grind

theorem tailBound (ha : Inside L a) : ((d.tail x).val a)^2 ≤ d.A x x*d.mass := by
  have t := inner d.complete d.speed.variation ha.1 ha.2 (le_refl _)
    (fun t l h => d.nn t ⟨le_trans ha.1 l,h⟩)
  have q := YLow.product (t.nonneg x) (t.nonneg one) (d.partialLe x ha) (d.partialLe one ha)
  rw [d.oneA] at q
  exact le_trans (t.cs x one) q

theorem bounded : d.B x x ≤ (L*d.mass)*d.A x x := by
  have e := jd d.complete (regularC 1) (d.tail x) (d.tail x)
  have q := e.increment d.complete (le_refl 0) (le_of_lt d.len) (le_refl _) (x:=0)
    (y:=d.A x x*d.mass) (by
      intro t lo hi
      have := d.tailBound x ⟨lo,hi⟩
      have := sq_nonneg (a:=(d.tail x).val t)
      unfold mult
      grind)
  rw [jzero d.complete (regularC 1) (le_of_lt d.len)] at q
  unfold B
  grind

#print axioms bounded
end Segment

namespace Segment
variable (d : Segment w L K) (x y : Test L)

noncomputable def reversed (t : R) := (d.tail one).val (L-t)
noncomputable def area (t : R) :=
  d.B one one-J (fun _ => 1) (d.tail one) (d.tail one) (L-t)

theorem revMass : Geo.Mass d.reversed L K d.mass := by
  refine ⟨d.len,d.bound,d.massPositive,?_,?_,?_⟩
  · unfold reversed
    rw [show L-0=L by grind,d.tailR]
  · unfold reversed
    rw [show L-L=0 by grind,d.tailL,massIdentity]
    rfl
  intro a b ha ab bl
  have s := (d.tailD one).increment d.complete (show 0 ≤ L-b by grind)
    (show L-b ≤ L-a by grind) (show L-a ≤ L by grind) (x:= -K) (y:=0) (by
      intro z l h
      have i : Inside L z := ⟨by grind,by grind⟩
      have := d.nn z i
      have := d.upper z i
      change -K ≤ -(w z*1) ∧ -(w z*1) ≤ 0
      grind)
  unfold reversed
  grind

theorem revIntegral : Geo.Integral d.reversed L (d.B one one) d.area := by
  refine ⟨?_,?_,?_⟩
  · unfold area B
    rw [show L-0=L by grind]
    grind
  · unfold area
    rw [show L-L=0 by grind,jzero d.complete (regularC 1) (le_of_lt d.len)]
    grind
  intro a b ha ab bl
  have s := (jd d.complete (regularC 1) (d.tail one) (d.tail one)).increment d.complete
    (show 0 ≤ L-b by grind) (show L-b ≤ L-a by grind)
    (show L-a ≤ L by grind) (x:=(d.reversed a)^2) (y:=(d.reversed b)^2) (by
      intro z l h
      have az : a ≤ L-z := by grind
      have zb : L-z ≤ b := by grind
      have q := d.revMass.sq ha az (le_trans zb bl)
      have p := d.revMass.sq (le_trans ha az) zb bl
      unfold reversed at *
      rw [show L-(L-z)=z by grind] at q p
      unfold mult
      grind)
  unfold area
  grind

theorem boundMass : 3*K*d.B one one ≤ 3*K*d.mass^2*L-2*d.mass^3 :=
  Geo.upper d.complete d.revMass d.revIntegral

#print axioms boundMass
end Segment

end Short.RI
