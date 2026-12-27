import CorrectProfiles
import CorrectWindows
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
include f
variable {r x z d H B : R}
theorem shiftBound (l : 0≤r) (xp : Raw.moment t.m*(S 0).v≤(S 0).d) :
    0≤(Raw.T b c P S t.m r).v := by
  have j := mul_le_mul_of_nonneg_left (Raw.offsetBound f t.m l xp) (le_of_lt (Raw.loadPos f t.m))
  have v : Raw.load b c t.m*((S 0).v*t.m.model.mass)=Raw.unit b c*(S 0).v := by
    unfold Raw.load
    rw [show Raw.unit b c*t.m.model.mass⁻¹*((S 0).v*t.m.model.mass)=
      Raw.unit b c*(S 0).v*(t.m.model.mass⁻¹*t.m.model.mass) by grind,
      Field.inv_mul_cancel (by have := mp t.m;grind),Semiring.mul_one]
  simp only [Raw.T,Raw.shiftP,scale,normalize,times,fixed,YLow.add]
  unfold Raw.load at *
  grind

theorem ampBound (l : 0≤r) (h0 : 0≤H) (g : Raw.moment t.m-A 1≤t.e*H)
    (u : d*(1+Raw.moment t.m*r)≤A 2) (j : r=t.e*z) :
    0≤(Raw.G W t.m r).v ∧ 1+t.e^2*(d*z^2-H*z)≤(Raw.G W t.m r).v := by
  have h := Raw.amp f t.m l (mul_nonneg (le_of_lt t.ep) h0) g u
  have v := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos_iff.mpr (mp t.m)))
  rw [Semiring.mul_assoc,Field.mul_inv_cancel (by have := mp t.m;grind),Semiring.mul_one] at v
  change 0≤(W r).v*(normalize t.m.model r).v ∧ _
  refine ⟨mul_nonneg (le_trans (f.power.nn 0) (f.gives.signs r l).1)
    ((regulated t.m).tail _ l).nn,?_⟩
  simp only [Raw.G,times,normalize]
  rw [j] at v ⊢
  grind

theorem energy (l : 0<r) (hp : 0≤H) (bp : 0≤B) (dp : 0<d)
    (g : Raw.moment t.m-A 1≤t.e*H) (sl : Raw.moment t.m*(S 0).v≤(S 0).d)
    (u : d*(1+Raw.moment t.m*r)≤A 2) (j : r=t.e*z)
    (xp : 0<x) (i : x^2*r=t.e^2) (tiny : t.e≤1)
    (be : Raw.coeff b c k t.m=t.e^4*B) :
    Energy H a.v⁻¹ B a.d d x z t.e (a.cost b c P S Y U r) := by
  have h := le_of_lt l
  have zp : 0≤z := YLow.cancel t.ep (by grind)
  have e2 : 0<t.e^2 := by have := mul_pos t.ep t.ep;grind
  have t0 : x^2*z=t.e := by
    rw [j] at i
    exact le_antisymm (YLow.cancel t.ep (by grind)) (YLow.cancel t.ep (by grind))
  have q := (Barrier.scaled a.n t.ep xp l i t.ke a.dy a.vp a.tp a.fits _ (a.value r)).1
  rw [←a.value r] at q
  obtain ⟨gp,gb⟩ := ampBound f h hp g u j
  have y : 1≤(scale k⁻¹ Y r).v := by
    have m := mul_le_mul_of_nonneg_left (floorPath t.seg.complete f.yp h) (le_of_lt (inv_pos_iff.mpr f.kp))
    rw [f.y0,Field.inv_mul_cancel (by have := f.kp;grind)] at m
    exact m
  let term := t.e^2*B*x^2
  have tp : 0≤term := mul_nonneg (mul_nonneg (le_of_lt e2) bp) sq_nonneg
  have w := mul_le_mul_of_nonneg_left y tp
  refine ⟨t.ep,le_of_lt xp,zp,t0,tiny,le_of_lt (inv_pos_iff.mpr a.vp),le_of_lt a.dp,hp,dp,
    _,(Raw.G W t.m r).v+term*(scale k⁻¹ Y r).v,by grind,q,by unfold term at *;grind,?_⟩
  have := mul_nonneg (le_of_lt (mul_pos a.vp t.ep)) (shiftBound f h sl)
  have e : t.e^4*B=r*term := by
    unfold term;rw [show r*(t.e^2*B*x^2)=(x^2*r)*(t.e^2*B) by grind,i];grind
  rw [a.evaluated f h,be,e];grind
#print axioms energy
end Stripe
end Tip
end Correct
