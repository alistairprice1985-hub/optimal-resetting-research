import CorrectShape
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
include f
theorem algebra (l : 0 ≤ r) :
    (T b c P X m r).v + (r*(G W m r).v+coeff b c k m*(scale k⁻¹ Y r).v)*((n.Z r).v)⁻¹ =
    load b c m*raw P X Y U m.model.X n.model.X r -
      (load b c m*(P 0).v+unit b c*(X 0).v) := by
  have u : unit b c*(b*c)=1 := Field.inv_mul_cancel (by have := mul_pos f.bp f.cp;grind)
  have v := Field.mul_inv_cancel (a:=k) (by have := f.kp;grind)
  have h : unit b c*m.model.mass⁻¹*k*(k⁻¹*(Y r).v)=unit b c*m.model.mass⁻¹*(Y r).v := by
    rw [show unit b c*m.model.mass⁻¹*k*(k⁻¹*(Y r).v)=unit b c*m.model.mass⁻¹*(k*k⁻¹)*(Y r).v by grind,v];grind
  have j : unit b c*m.model.mass⁻¹*(b*c*(W r).v)=m.model.mass⁻¹*(W r).v := by
    rw [show unit b c*m.model.mass⁻¹*(b*c*(W r).v)=unit b c*(b*c)*(m.model.mass⁻¹*(W r).v) by grind,u];grind
  rw [(axis n l).2]
  simp only [raw,val,profile,YLow.mean,interval,junction,YLow.add,times,rate,
    T,G,load,shiftP,scale,fixed,normalize,coeff,Short.Green.Arm.X, f.norm r l,h]
  rw [show unit b c*m.model.mass⁻¹*((P r).v+(X r).v*m.model.rho r+
    ((Y r).v+b*c*(W r).v*(r*m.model.rho r))*n.model.rho r)=
    unit b c*m.model.mass⁻¹*((P r).v+(X r).v*m.model.rho r+(Y r).v*n.model.rho r)+
      unit b c*m.model.mass⁻¹*(b*c*(W r).v)*(r*m.model.rho r)*n.model.rho r by grind,j]
  grind
#print axioms algebra
end Raw
end Correct
