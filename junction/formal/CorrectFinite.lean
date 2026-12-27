import CorrectCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Finite
variable {v e d B w t h n m K L : R}
theorem scaleDepth (dy : d*(v*t)=e^3) (ke : K*e^8=1) (mass : n=L+(K-1)*t)
    (height : 1-e^2*w=v*e*(e^4*B)*n) :
    (1-e^2*w-v*e^5*B*L)*d=B*(1-e^8) := by
  rw [height,mass,show (v*e*(e^4*B)*(L+(K-1)*t)-v*e^5*B*L)*d=
    B*(K-1)*e^5*(d*(v*t)) by grind,dy,
    show B*(K-1)*e^5*e^3=B*(K*e^8-e^8) by grind,ke]

theorem small (vp : 0<v) (ep : 0<e) (dp : 0<d) (bp : 0<B)
    (dy : d*(v*t)=e^3) (height : 1-e^2*w=v*e*(e^4*B)*n)
    (bound : 3*m≤(3*(v*e)+t)*n+10*L^2)
    (safe : 1-e^2*w+10*e^2*B*L^2*v^2*d<3*(w-h)*v^2*d) :
    (e^4*B)*m<1-e^2*h := by
  have mult : 0<e^2*v^2*d := by
    have := mul_pos (mul_pos (mul_pos ep ep) (mul_pos vp vp)) dp;grind
  have q := mul_lt_mul_of_pos_left safe (show 0<e^2 by have := mul_pos ep ep;grind)
  have h1 : 3*v^2*d*(e^4*B)*(3*(v*e)*n)=9*v^2*d*(1-e^2*w) := by rw [height];grind
  have h2 : 3*v^2*d*(e^4*B)*(t*n)=3*e^2*(1-e^2*w) := by
    rw [height,show 3*v^2*d*(e^4*B)*(t*n)=3*v*(e^4*B)*n*(d*(v*t)) by grind,dy];grind
  have g : 0<3*v^2*d := by have := mul_pos (mul_pos vp vp) dp;grind
  have x := mul_le_mul_of_nonneg_left bound
    (le_of_lt (mul_pos g (mul_pos (show 0<e^4 by have a := mul_pos ep ep;have := mul_pos a a;grind) bp)))
  apply (mul_lt_mul_iff_of_pos_left (show 0<9*v^2*d by grind)).mp
  grind

theorem convert {k c b M : R} (p : 0<b) (q : 0<c) (u : 0<M)
    (a : (b*c)⁻¹*M⁻¹*k*m<1-e^2*h) :
    k*m<b*c*M*(1-e^2*h) := by
  have i := mul_pos p q
  have y := (mul_lt_mul_iff_of_pos_left (mul_pos i u)).mpr a
  rw [show b*c*M*((b*c)⁻¹*M⁻¹*k*m)=((b*c)*(b*c)⁻¹)*(M*M⁻¹)*(k*m) by grind,
    Field.mul_inv_cancel (by grind),Field.mul_inv_cancel (by grind)] at y
  grind
#print axioms small
end Finite
end Correct
