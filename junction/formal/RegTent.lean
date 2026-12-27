import RegFlat
import RegBasis
import InverseArmEndpoint
import CrLaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open InverseArm

theorem idPr (hc : CompleteUnit R) (L : R) : Pr L (fun t => t) (fun _ => 1) :=
  (Pr.affine hc L 0 1).change (by intro x _; grind)

noncomputable def gate (z : R) := fun t => 1-stepAt z t

theorem gate_reg (z L : R) : Reg L (gate z) :=
  (regularC 1).sub (ofBV (stepBV L z))

theorem clip (hc : CompleteUnit R) (hz : 0 ≤ z) : Pr L (Cr.low z) (gate z) := by
  refine ⟨gate_reg z L,?_⟩
  intro x hx
  have l := hx.1
  have e := (gate_reg z L).zero hc (le_trans l hx.2)
  have p := Pr.primitive (gate_reg z L) hc
  have q (y : R) (j : Inside L y) (h : y ≤ z) : I (gate z) y=y := by
    have b := p.increment (x:=1) (y:=1) hc (le_refl _) j.1 j.2 (by
      intro t _ r
      unfold gate stepAt
      split <;> grind)
    grind
  by_cases h : x ≤ z
  · rw [q x hx h]
    unfold Cr.low; split <;> split <;> grind
  have c := p.flat hc hz (by grind : z ≤ x) hx.2 (by
    intro t ht _; unfold gate stepAt; split <;> grind)
  rw [←c,q z ⟨hz,le_trans (by grind) hx.2⟩ (le_refl _)]
  unfold Cr.low; split <;> split <;> grind

noncomputable def hatGrad (z : R) := fun t => 2*gate z t-gate (2*z) t

theorem hatPr (hc : CompleteUnit R) (hz : 0 < z) (L : R) : Pr L (tent z) (hatGrad z) := by
  apply (((clip (L:=L) hc (le_of_lt hz)).scale hc 2).minus (clip hc (by grind : 0 ≤ 2*z)) hc).change
  intro x hx
  unfold tent Cr.low
  split <;> split <;> split <;> grind

theorem hatSquare (hz : 0 < z) (x : R) : hatGrad z x*hatGrad z x=gate (2*z) x := by
  unfold hatGrad gate stepAt
  split <;> split <;> grind

theorem gateSquare (z x : R) : gate z x*gate z x=gate z x := by
  unfold gate stepAt
  split <;> grind

#print axioms hatPr

end Short.RI
