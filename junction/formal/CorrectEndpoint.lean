import CorrectFloor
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
include f
theorem zeroFloor (l : 0<r) (hp : 0≤h) (q : moment m-A 1≤h)
    (xp : moment m*(X 0).v≤(X 0).d)
    (small : k*moment n < b*c*m.model.mass*(1-h*r)) :
    raw P X Y U m.model.X n.model.X 0 < raw P X Y U m.model.X n.model.X r := by
  have hr := le_of_lt l
  have j := offsetBound f m hr xp
  have u := amp f m hr hp q (d:=0) (by have := f.power.nn 2;grind)
  have x := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos f.bp f.cp))
  have z := floorPath s.complete f.yp hr
  rw [f.y0] at z
  have t : k*(1+moment n*r)<(Y r).v+(U r).v*(r*m.model.rho r) := by
    rw [f.norm r hr]
    have := (mul_lt_mul_iff_of_pos_right l).mpr
      (show k*moment n < b*c*((W r).v*m.model.rho r) by grind)
    grind
  have := mul_le_mul_of_nonneg_left (jensen n hr) (le_of_lt f.kp)
  have := (mul_lt_mul_iff_of_pos_right (n.rhoPositive hr)).mpr t
  have a : m.model.rho 0=m.model.mass := rfl
  have e : n.model.rho 0=n.model.mass := rfl
  simp only [raw,val,profile,YLow.mean,interval,junction,YLow.add,times,rate,
    Short.Green.Arm.X,f.y0,a,e]
  grind

theorem endpointWindow (l : 0<r) (hp : 0≤h) (q : moment m-A 1≤h)
    (xp : moment m*(X 0).v≤(X 0).d) (bound : r≤d)
    (small : k*moment n < b*c*m.model.mass*(1-h*d)) :
    raw P X Y U m.model.X n.model.X 0 < raw P X Y U m.model.X n.model.X r := by
  apply zeroFloor f m n l hp q xp
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound hp)
    (le_of_lt (mul_pos (mul_pos f.bp f.cp) (mp m)))
  grind
#print axioms endpointWindow
end Raw
end Correct
