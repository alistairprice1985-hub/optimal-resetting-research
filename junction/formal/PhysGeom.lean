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
  have s := sandwich d.complete (d.tailD one) (show 0 ≤ L-b by grind)
    (show L-b ≤ L-a by grind) (r:= -K) (t:=0) (by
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
    rw [show L-L=0 by grind,jzero d.complete (regularC 1)]
    grind
  intro a b ha ab bl
  have s := sandwich d.complete (jd d.complete (regularC 1) (d.tail one) (d.tail one))
    (show 0 ≤ L-b by grind) (show L-b ≤ L-a by grind)
    (r:=(d.reversed a)^2) (t:=(d.reversed b)^2) (by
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
end Short.Phys
