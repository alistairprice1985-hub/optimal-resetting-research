import CorrectFrame
import CorrectCompare
import CorrectExpand
import CorrectPenalty
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Sample (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    extends Frame R where
  p : R
  D : R
  tilt : Tilt T b p D
  exp : Expansion G b (e*H)

namespace Sample
variable (f : Sample R)
def g := f.exp.quadratic
def L := f.exp.allowance
def slope := f.D*(1-f.e*f.H*f.b+f.g*f.b^2)

theorem step (hc : CompleteUnit R) (s : R) (l : 0 ≤ s) (u : s ≤ f.b) :
    (f.b-s)*f.slope ≤ ((f.T f.b).v-(f.T s).v)*(f.G f.b).v := by
  have h := (f.pic.tInc hc f.tilt l u (le_refl _)).1
  have j := f.pic.gp f.b (le_of_lt f.upper) (le_refl _)
  have v := f.exp.at0 (le_of_lt (mul_pos f.ep f.hp)) (le_of_lt f.upper) f.pic.g0
  have := mul_le_mul_of_nonneg_right h j
  have := mul_le_mul_of_nonneg_left
    (show 1-f.e*f.H*f.b+f.g*f.b^2 ≤ (f.G f.b).v by unfold g; grind)
    (mul_nonneg (show 0 ≤ f.b-s by grind) f.tilt.dp)
  unfold slope; grind

theorem secant (hc : CompleteUnit R) {x : R} (xp : 0 < x) (l : f.u*x < 1) :
    left x f.u ≤ right f.H f.slope f.g f.z f.v f.B f.L f.e x := by
  have xt := mul_pos f.ep xp
  have ux : f.t*(f.u*x)=f.e*x := by rw [←Semiring.mul_assoc,f.ratio]
  have lt : f.e*x<f.t := by
    have := mul_lt_mul_of_pos_left l f.tp
    rw [ux] at this
    grind
  have s := f.pic.secant hc f.tilt f.arm _ xt lt f.root (pos4 f.ep) f.norm ux
  have b : f.e*x*(f.e*x) ≤ f.b := by
    rw [f.root]
    have := mul_pos (show 0 < f.t-f.e*x by grind) (show 0 < f.t+f.e*x by have := f.tp; grind)
    grind
  have h := f.exp.diff (le_of_lt (mul_pos f.ep f.hp)) (le_of_lt (mul_pos xt xt)) b
  have q := f.step hc _ (le_of_lt (mul_pos xt xt)) b
  change _ ≤ f.e*f.H*f.b-f.g*f.b^2+f.L*(f.e*x*(f.e*x))^2 at h
  rw [f.scale] at h q s
  apply simplifySecant f.ep f.vp h q
  exact le_trans s (by grind)

structure Zero (f : Sample R) : Prop where
  left : f.a=0
  cap : ∀ x, Within f.n x → f.β x ≤ 1
  quadratic : Quadratic f.l
  ramp : ∀ t, 0 < t → t ≤ f.n → RampTrial f.l f.β f.Z f.b t

theorem endpoint (hc : CompleteUnit R) (q : f.Zero) {τ : R} (p : 0 < τ) (u : τ ≤ 1) :
    f.z*(1-τ) ≤ cost f.H f.slope f.g f.z f.v f.B f.e f.u τ := by
  have c := f.pic.contacts
  rw [q.left] at c
  obtain ⟨_,_,a⟩ := f.arm 0 (le_refl _) (le_of_lt f.upper)
  have k := a.cap
  have hp := a.length
  have j := mul_pos p hp
  have t : τ*f.n ≤ f.n := by have := mul_le_mul_of_nonneg_right u (le_of_lt hp); grind
  obtain ⟨r,h⟩ := c.endpoint f.arm q.cap q.quadratic j t (q.ramp _ j t)
  have b := f.pic.originBound hc f.tilt
  have y := penalty hp k p h b
  have g := f.exp.at0 (le_of_lt (mul_pos f.ep f.hp)) (le_of_lt f.upper) f.pic.g0
  have w := f.step hc 0 (le_refl _) (le_of_lt f.upper)
  rw [f.pic.t0] at w
  obtain ⟨s,l,i,_⟩ := smaller f.upper f.upper
  have x := (f.pic.tControl hc f.tilt l i).2
  have xe : f.b*(f.e*f.v*(f.T 0).d) ≤ 2 := by grind
  have z := slopeCap f.root f.ratio xe
  rw [f.pic.start,show f.e*f.v*(f.e^4*f.B)=f.e^5*(f.v*f.B) by grind] at r
  rw [←r,f.scale] at y
  change _ ≤ f.e*f.H*f.b-f.g*f.b^2 at g
  rw [f.scale] at g w
  have vv : f.e*f.z*f.slope ≤ (f.T (f.e*f.z)).v*(f.G (f.e*f.z)).v := by grind
  refine simplifyOrigin f.ep f.vp f.bp f.zp g vv z ?_ f.contrast
  exact le_trans y (by grind)
#print axioms secant
#print axioms endpoint
end Sample
end Correct
