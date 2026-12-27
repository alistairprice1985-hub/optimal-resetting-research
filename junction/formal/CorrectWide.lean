import CorrectEnd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
structure Wide (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  J : R → Jet R
  Z : R → Jet R
  T : R → Jet R
  Y : R → Jet R
  G : R → Jet R
  n : R
  l : Integral R n
  β : R → R
  K : R
  e : R
  H : R
  v : R
  B : R
  a : R
  b : R
  t : R
  u : R
  z : R
  d : R
  C : R
  ep : 0 < e
  hp : 0 < H
  vp : 0 < v
  bp : 0 < B
  tp : 0 < t
  root : b=t*t
  scale : b=e*z
  ratio : t*u=e
  contrast : K*e^8=1
  pic : Picture J Z T G Y a b (e*v) (e^4*B)
  arm : OnArm l β Z K b
  P : R → Jet R
  X : R → Jet R
  W : R → Jet R
  φ : R → Jet R
  p : R
  q : R
  L : R
  ν : R
  D : R
  w : R
  phys : ShortArm φ p → Physical T G Y P X W φ (e^4*B) b (e*H) p ν d D
  cp : 1 ≤ C
  cap : 2 ≤ d*C
  init : e^4*B ≤ C*e^4*d
  A : Nat → R
  entire : Entire A
  series : Realizes A W
  wp : 0 ≤ w
  wu : w ≤ A 2
  density : R → R
  len : R
  scaled : R
  ell : R
  seg : Segment density len K
  sol : Solver seg
  resp : φ=normalize sol.model
  moment : p=sol.model.loss 0*sol.model.mass⁻¹
  second : q=sol.model.energy 0*sol.model.mass⁻¹
  size : L=sol.model.C
  length : len=e^4*scaled
  mass : ell=e^4*sol.model.mass

namespace Wide
variable (f : Wide R)
include f
theorem physical : Physical f.T f.G f.Y f.P f.X f.W f.φ (f.e^4*f.B) f.b (f.e*f.H) f.p f.ν f.d f.D := by
  apply f.phys
  rw [f.resp,f.moment]
  exact regulated f.sol

theorem ep4 : 0<f.e^4 := by
  have t := mul_pos f.ep f.ep
  have := mul_pos t t
  grind

theorem momentBound :
    24*f.p+(4*f.ell-3*f.scaled)^2 ≤ 9*f.scaled^2 := by
  obtain ⟨_,_,a,b⟩ := f.sol.geometry
  have j := Geo.upper f.seg.complete a b
  have q := mp f.sol
  have t : f.sol.model.loss 0=f.p*f.sol.model.mass := by
    rw [f.moment,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  rw [t] at j
  conv at j => rhs; lhs; rhs; rw [f.length]
  have h := mul_le_mul_of_nonneg_left j (le_of_lt (mul_pos f.ep4 f.ep4))
  rw [show f.e^4*f.e^4=f.e^8 by grind,
    show f.e^8*(3*f.K*(f.p*f.sol.model.mass))=(f.K*f.e^8)*(3*f.p*f.sol.model.mass) by grind,
    show f.e^8*(3*f.K*f.sol.model.mass^2*(f.e^4*f.scaled)-2*f.sol.model.mass^3)=
      (f.K*f.e^8)*(3*f.sol.model.mass^2*(f.e^4*f.scaled))-2*f.e^8*f.sol.model.mass^3 by grind,
    f.contrast] at h
  rw [f.mass]
  apply YLow.cancel q
  grind


theorem broad (hc : CompleteUnit R) : f.b ≤ f.e*f.C*f.H := by
  let a : Frame R := ⟨f.J,f.Z,f.T,f.Y,f.G,f.n,f.l,f.β,f.K,f.e,f.H,f.v,f.B,f.a,f.b,f.t,f.u,f.z,f.d,f.C,
    f.ep,f.hp,f.vp,f.bp,f.tp,f.root,f.scale,f.ratio,f.contrast,f.pic,
    f.physical.bounds hc f.cp f.cap f.init,f.arm⟩
  have t : f.z ≤ f.C*f.H := (a.localization hc).1
  have := mul_le_mul_of_nonneg_left t (le_of_lt f.ep)
  rw [f.scale]
  grind

theorem up : 0 < f.p*f.b := mul_pos f.physical.arm.hp (lt_of_le_of_lt f.pic.lo f.pic.lt)

theorem improve : Physical f.T f.G f.Y f.P f.X f.W f.φ (f.e^4*f.B) f.b
    (f.e*f.H) f.p (1+f.p*f.b)⁻¹ f.d f.D := by
  have m := f.physical
  have z : 0<1+f.p*f.b := by have := f.up;grind
  have r := Field.inv_mul_cancel (a:=1+f.p*f.b) (by grind)
  have j : f.ν ≤ (1+f.p*f.b)⁻¹ := (mul_le_mul_iff_of_pos_right z).mp (by rw [r];exact m.size)
  have i := YLow.product (le_of_lt m.vp) (le_of_lt m.vp) j j
  have k : f.ν^2 ≤ ((1+f.p*f.b)⁻¹)^2 := by grind
  have u : 0 ≤ f.D := by
    by_cases e : f.D < 0
    · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a:=f.ν)) (le_of_lt e)
      have := m.min;have := m.dp;grind
    grind
  refine ⟨m.xf,m.wf,m.yf,m.positive,m.arm,m.leg,m.pair,m.w0,m.y0,m.excess,m.hp,
    inv_pos_iff.mpr z,m.bp,m.dp,by grind,m.path,
    le_trans m.min (mul_le_mul_of_nonneg_right k u),?_,le_trans m.small k⟩
  intro x l h
  exact le_trans (m.quad _ l h) (mul_le_mul_of_nonneg_right j (m.wf.signs x l).2.2)

def resolved (h : 4*f.p*f.b ≤ 1) : Resolved R :=
  ⟨f.J,f.Z,f.T,f.Y,f.G,f.n,f.l,f.β,f.K,f.e,f.H,f.v,f.B,f.a,f.b,f.t,f.u,f.z,f.d,f.C,
   f.ep,f.hp,f.vp,f.bp,f.tp,f.root,f.scale,f.ratio,f.contrast,f.pic,f.arm,
   f.P,f.X,f.W,f.φ,f.p,f.q,f.L,(1+f.p*f.b)⁻¹,f.D,f.w,fun _ => f.improve,h,f.cp,f.cap,f.init,
   f.A,f.entire,f.series,f.wp,f.wu,f.density,f.len,f.scaled,f.ell,f.seg,f.sol,f.resp,
   f.moment,f.second,f.size,f.length,f.mass⟩

#print axioms resolved
#print axioms broad
end Wide
end Correct
