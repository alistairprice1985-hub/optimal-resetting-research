import CorrectGreen
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
structure Resolved (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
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
  small : 4*p*b ≤ 1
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

namespace Resolved
variable (f : Resolved R)
include f
theorem physical : Physical f.T f.G f.Y f.P f.X f.W f.φ (f.e^4*f.B) f.b (f.e*f.H) f.p f.ν f.d f.D := by
  apply f.phys
  rw [f.resp,f.moment]
  exact regulated f.sol

theorem estimate {r : R} (pr : 0 ≤ r) :
    (f.φ r).v ≤ 1 ∧ 1-f.p*r ≤ (f.φ r).v ∧
    1-f.p*r+f.q*r^2-f.L^3*r^3 ≤ (f.φ r).v ∧ (f.φ r).v ≤ 1-f.p*r+f.q*r^2 := by
  rw [f.resp,f.moment,f.second,f.size]
  exact GreenArm.compare _ f.seg.complete (mp f.sol) (lp f.sol) pr (resolves f.sol pr)

noncomputable def expansion (hc : CompleteUnit R) : Expansion f.G f.b (f.e*f.H) := by
  let rem := remainderSeries hc f.physical.arm f.entire f.series.val f.wu
  have s : 0 ≤ f.L := by rw [f.size]; exact f.sol.model.c
  refine ⟨fun x => (f.φ x).v, f.A 1, f.p, f.q, f.w, f.L^3, Classical.choose rem,
    ?_, ?_, le_of_lt f.physical.arm.hp, f.wp, ?_, ?_, fun _ l _ => (f.estimate l).1,
    fun _ l _ => (f.estimate l).2.1, fun _ l _ => (f.estimate l).2.2,
    fun r i j => (Classical.choose_spec rem).2 r f.b i j⟩
  · rw [←f.series.at0.2,f.physical.excess]
  · rw [←f.series.at0.2]; exact (f.series.signs 0 (le_refl _)).2.2.1
  · have := mul_nonneg s (mul_nonneg s s); grind
  · intro r l _
    rw [f.physical.pair r l,←f.physical.w0, f.series.at0.1]
    exact (Classical.choose_spec rem).1 r l

noncomputable def sample (hc : CompleteUnit R) : Sample R where
  toFrame := ⟨f.J,f.Z,f.T,f.Y,f.G,f.n,f.l,f.β,f.K,f.e,f.H,f.v,f.B,f.a,f.b,f.t,f.u,f.z,f.d,f.C,
    f.ep,f.hp,f.vp,f.bp,f.tp,f.root,f.scale,f.ratio,f.contrast,f.pic,
    f.physical.bounds hc f.cp f.cap f.init,f.arm⟩
  p := 2*f.p
  D := f.ν^2*f.D
  tilt := f.physical.tilt hc f.small
  exp := f.expansion hc
end Resolved

#print axioms Resolved.sample
end Correct
