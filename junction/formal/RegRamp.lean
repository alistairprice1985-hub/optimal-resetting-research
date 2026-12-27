import RegVariation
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
variable {β q : R → R} {Z : R}
noncomputable def chord (t x : R) := 1-t⁻¹*Cr.low t x

theorem chordPr (hc : CompleteUnit R) (ht : 0 < t) (n : R) :
    Pr n (chord t) (fun x => -(t⁻¹*gate t x)) := by
  have a := (Pr.const hc 1).minus ((clip (L:=n) hc (le_of_lt ht)).scale hc t⁻¹) hc
  rw [show (fun x => -(t⁻¹*gate t x))=(fun x => 0-t⁻¹*gate t x) by funext x; grind]
  exact a

theorem chordEnd (ht : 0 < t) (hx : t ≤ x) : chord t x=0 := by
  unfold chord Cr.low
  rw [if_pos hx,Field.inv_mul_cancel (by grind)]
  grind

theorem chordWeight (hc : CompleteUnit R) (b : Reg n β) (ht : 0 < t) (m : t ≤ n) :
    I (wt β (wt (chord t) (chord t))) n-I (wt β (wt (chord t) (chord t))) 0=
    amount (dar hc n) β t := by
  have w := (chordPr hc ht n).reg hc
  have a := Pr.primitive (b.mul (w.mul w)) hc
  have d : Reg n (ramp t) := (dar hc n).rampOk t
  have p := Pr.primitive (b.mul (d.mul d)) hc
  have q := a.delta p hc (le_refl _) (le_of_lt ht) m (by
    intro x i j
    have y : chord t x=ramp t x := by
      unfold chord ramp Cr.low; rw [if_neg (by grind : ¬t ≤ x)]
    unfold wt; rw [y])
  have z := a.flat hc (le_of_lt ht) m (le_refl _) (by
    intro x i j
    unfold wt
    rw [chordEnd ht (le_of_lt i)]; grind)
  rw [←z]
  exact q

theorem rampCost (hc : CompleteUnit R) (hr : 0 ≤ r)
    (b : Reg n β) (hp : ∀ x, Inside n x → 0 ≤ β x)
    (p : Flow n β r Z g q) (ht : 0 < t) (m : t ≤ n) :
    Z ≤ t⁻¹+r*amount (dar hc n) β t := by
  have w := (chordPr hc ht n).reg hc
  have a := Pr.primitive (b.mul (w.mul w)) hc
  have c := Pr.primitive (gate_reg t n) hc
  have v := (c.scale hc (t⁻¹*t⁻¹)).plus (a.scale hc r) hc
  have i : chord t 0=1 := by unfold chord Cr.low; rw [if_neg (by grind : ¬t ≤ 0)]; grind
  have u := variation hc (le_trans (le_of_lt ht) m) hr hp p
    (chordPr hc ht n) i (chordEnd ht m) v (by
      intro x _
      unfold wt
      have := gateSquare t x
      rw [show t⁻¹*gate t x*(t⁻¹*gate t x)=t⁻¹*t⁻¹*(gate t x*gate t x) by grind,this])
  rw [←chordWeight hc b ht m]
  have j : t⁻¹*t⁻¹*(I (gate t) n-I (gate t) 0)=t⁻¹ := by
    rw [gateTotal hc ht m,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  grind

#print axioms rampCost

end Short.RI
