import CorrectStripe
import CorrectShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
namespace Stripe
variable {t : Tip R} (a : Stripe t)
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
variable (f : PathParts b c k P S Y U W A)
noncomputable def cost (a : Stripe t) (b c : R) (P S Y U : R → Jet R) (r : R) :=
  (t.e^2)⁻¹*(a.v*t.e*(Raw.load b c t.m*raw P S Y U t.m.model.X a.n.model.X r -
      (Raw.load b c t.m*(P 0).v+Raw.unit b c*(S 0).v))-1)
include f
theorem evaluated {r : R} (rp : 0≤r) :
    1+t.e^2*a.cost b c P S Y U r=
      a.v*t.e*((Raw.T b c P S t.m r).v+
      (r*(Raw.G W t.m r).v+Raw.coeff b c k t.m*(scale k⁻¹ Y r).v)*a.n.model.rho r) := by
  unfold cost
  rw [←Semiring.mul_assoc (t.e^2) ((t.e^2)⁻¹),Field.mul_inv_cancel (by have := mul_pos t.ep t.ep;grind),
    ←Raw.algebra f t.m a.n rp,(Raw.axis a.n rp).2]
  grind

theorem initial : 1+t.e^2*a.cost b c P S Y U 0=a.v*t.e*Raw.coeff b c k t.m*a.n.model.mass := by
  have h : a.n.model.rho 0=a.n.model.mass := rfl
  have y : (scale k⁻¹ Y 0).v=1 := by
    simp only [scale,times,fixed,f.y0]
    exact Field.inv_mul_cancel (by have := f.kp;grind)
  rw [a.evaluated f (le_refl _),Raw.zero f t.m,y,h]
  grind

theorem rearrange {r x z g d B : R}
    (rp : 0≤r) (i : x^2*r=t.e^2) (j : r=t.e*z)
    (h : (Raw.G W t.m r).v=1+t.e^2*g)
    (l : (Raw.T b c P S t.m r).v=r*d) (u : Raw.coeff b c k t.m=t.e^4*B) :
    a.cost b c P S Y U r=a.v*z*d+
      (g+B*(scale k⁻¹ Y r).v*x^2)*(1+t.e^2*a.input r)+a.input r := by
  have c0 : t.e^4*B=r*(t.e^2*B*x^2) := by
    rw [show r*(t.e^2*B*x^2)=(x^2*r)*(t.e^2*B) by grind,i];grind
  have y := a.evaluated f rp
  rw [h,l,u,c0] at y
  have k0 : a.v*t.e*(r*d+(r*(1+t.e^2*g)+r*(t.e^2*B*x^2)*(scale k⁻¹ Y r).v)*a.n.model.rho r)=
      a.v*t.e*r*d+(1+t.e^2*(g+B*(scale k⁻¹ Y r).v*x^2))*(a.v*t.e*(r*a.n.model.rho r)) := by grind
  rw [k0,a.value r,show a.v*t.e*r*d=t.e^2*(a.v*z*d) by rw [j];grind] at y
  have e2 : 0<t.e^2 := by have := mul_pos t.ep t.ep;grind
  exact le_antisymm (YLow.cancel e2 (by grind)) (YLow.cancel e2 (by grind))
#print axioms rearrange
end Stripe
end Tip
end Correct
