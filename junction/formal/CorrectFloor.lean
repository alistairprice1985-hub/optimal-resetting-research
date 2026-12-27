import CorrectAlgebra
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
namespace Raw
variable {A : Nat → R} {s : Segment w L K} {t : Segment v M K}
variable (f : PathParts b c k P X Y U W A) (m : Solver s) (n : Solver t)
variable {h p q d : R}
noncomputable def moment (m : Solver s) := m.model.loss 0*m.model.mass⁻¹

theorem jensen (l : 0≤r) :
    m.model.mass ≤ (1+moment m*r)*m.model.rho r := by
  have v := (regulated m).jensen s.complete l
  have a := mp m
  have u := Field.mul_inv_cancel (a:=m.model.mass) (by grind)
  apply YLow.cancel (inv_pos_iff.mpr a)
  change 1≤(1+moment m*r)*(m.model.rho r*m.model.mass⁻¹) ∧ _ at v
  grind

theorem first (hc : CompleteUnit R) (x : PathFactor X) (l : 0≤r) :
    (X 0).v+r*(X 0).d ≤ (X r).v := by
  have := monotone hc (x.diff.sub (Short.D.id.mul (Short.D.const (X 0).d))) (le_refl _) l (by
    intro u h _
    have := monotone hc x.twice (le_refl _) (le_of_lt h) (fun t i _ => (x.signs t (le_of_lt i)).2.2)
    grind)
  grind

include f
theorem offsetBound (l : 0≤r) (xp : moment m*(X 0).v≤(X 0).d) :
    (P 0).v+(X 0).v*m.model.mass ≤ (P r).v+(X r).v*m.model.rho r := by
  have := monotone s.complete f.pp.diff (le_refl _) l
    (fun t i _ => (f.pp.pos t (le_of_lt i)).1)
  have := mul_le_mul_of_nonneg_left (jensen m l) (f.xp.signs 0 (le_refl _)).1
  have z : (X 0).v*(1+moment m*r) ≤ (X r).v := by
    have := first s.complete f.xp l
    have := mul_le_mul_of_nonneg_right xp l
    grind
  have := mul_le_mul_of_nonneg_right z (le_of_lt (m.rhoPositive l))
  grind

theorem pathFloor (l : 0≤r) : 1+A 1*r+A 2*r^2 ≤ (W r).v := by
  have z := (f.gives.val r l).1 3
  simp only [Moments.partialSum,term,Semiring.pow_zero,Semiring.pow_succ,f.one] at z
  grind

theorem amp (l : 0≤r) (hp : 0≤h) (q : moment m-A 1≤h)
    (u : d*(1+moment m*r)≤A 2) :
    (1-h*r+d*r^2)*m.model.mass ≤ (W r).v*m.model.rho r := by
  have p0 : 0<moment m := (regulated m).hp
  have i := mul_nonneg (le_of_lt p0) l
  have x : (1-h*r+d*r^2)*(1+moment m*r) ≤ (W r).v := by
    have := pathFloor f l
    have := mul_le_mul_of_nonneg_right u (sq_nonneg (a:=r))
    have := mul_nonneg (mul_nonneg (le_of_lt p0) hp) (sq_nonneg (a:=r))
    have := mul_le_mul_of_nonneg_right q l
    grind
  have j := mul_le_mul_of_nonneg_right x (le_of_lt (mp m))
  have t := mul_le_mul_of_nonneg_left (jensen m l) (le_trans (f.power.nn 0) (f.gives.signs r l).1)
  exact YLow.cancel (show 0<1+moment m*r by grind) (by grind)
#print axioms amp
#print axioms offsetBound
end Raw
end Correct
