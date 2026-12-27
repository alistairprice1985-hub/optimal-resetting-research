import CorrectConstant
import CorrectSpectrum
import CorrectRemainder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor
structure Input (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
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
  phys : Physical T G Y P X W φ (e^4*B) b (e*H) p ν d D
  small : 4*p*b ≤ 1
  cp : 1 ≤ C
  cap : 2 ≤ d*C
  init : e^4*B ≤ C*e^4*d
  A : Nat → R
  entire : Entire A
  series : Realizes A W
  wp : 0 ≤ w
  wu : w ≤ A 2
  spec : Spectrum φ p q L

namespace Input
variable (f : Input R)
include f
noncomputable def expansion (hc : CompleteUnit R) : Expansion f.G f.b (f.e*f.H) := by
  let rem := remainderSeries hc f.phys.arm f.entire f.series.val f.wu
  have s := f.spec.nonneg
  refine ⟨fun x => (f.φ x).v, f.A 1, f.p, f.q, f.w, f.L^3, Classical.choose rem,
    ?_, ?_, le_of_lt f.phys.arm.hp, f.wp, ?_, ?_, fun _ l _ => (f.spec.compare l).1,
    fun _ l _ => (f.spec.compare l).2.1, fun _ l _ => (f.spec.compare l).2.2,
    fun r i j => (Classical.choose_spec rem).2 r f.b i j⟩
  · rw [←f.series.at0.2,f.phys.excess]
  · rw [←f.series.at0.2]; exact (f.series.signs 0 (le_refl _)).2.2.1
  · have := mul_nonneg s (mul_nonneg s s); grind
  · intro r l _
    rw [f.phys.pair r l,←f.phys.w0, f.series.at0.1]
    exact (Classical.choose_spec rem).1 r l

noncomputable def sample (hc : CompleteUnit R) : Sample R where
  toFrame := ⟨f.J,f.Z,f.T,f.Y,f.G,f.n,f.l,f.β,f.K,f.e,f.H,f.v,f.B,f.a,f.b,f.t,f.u,f.z,f.d,f.C,
    f.ep,f.hp,f.vp,f.bp,f.tp,f.root,f.scale,f.ratio,f.contrast,f.pic,
    f.phys.bounds hc f.cp f.cap f.init,f.arm⟩
  p := 2*f.p
  D := f.ν^2*f.D
  tilt := f.phys.tilt hc f.small
  exp := f.expansion hc
end Input
structure PhysicalLimit (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Input R
  Δi : Nat → R
  Δ : R
  D : R
  d : R
  B : R
  α : R
  w : R
  q : R
  C : R
  L : R
  eLim : Lim (fun i => (f i).e) 0
  excess : ∀ i, 8*(f i).H ≤ 3*Δi i
  lim : Lim Δi Δ
  nu : Lim (fun i => (f i).ν) 1
  dLim : Lim (fun i => (f i).D) D
  gain : Lim (fun i => (f i).d) d
  bLim : Lim (fun i => (f i).B) B
  aLim : Lim (fun i => (f i).A 1) α
  wLim : Lim (fun i => (f i).w) w
  qLim : Lim (fun i => (f i).q) q
  cLim : Lim (fun i => (f i).C) C
  lLim : Lim (fun i => (f i).L) L
  bp : 0 < B
  dp : 0 < D
  gainPos : 0 < d
  gp : 0 < q+w-α^2
namespace PhysicalLimit
variable (a : PhysicalLimit R)
noncomputable def regime (hc : CompleteUnit R) : Regime R where
  f i := (a.f i).sample hc
  Δi := a.Δi
  Δ := a.Δ
  D := a.D
  d := a.d
  B := a.B
  α := a.α
  w := a.w
  q := a.q
  C := a.C
  L := a.L^3
  eLim := a.eLim
  excess := a.excess
  lim := a.lim
  dLim := (a.nu.sq.mul a.dLim).congr (fun _ => rfl) (by grind)
  gain := a.gain
  bLim := a.bLim
  aLim := a.aLim
  wLim := a.wLim
  qLim := a.qLim
  cLim := a.cLim
  lLim := a.lLim.cube
  bp := a.bp
  dp := a.dp
  gainPos := a.gainPos
  gp := a.gp

def endpoint := Late (fun i => let f := a.f i
  f.a=0 ∧ (∀ x, Within f.n x → f.β x ≤ 1) ∧ Quadratic f.l ∧
  ∀ t, 0 < t → t ≤ f.n → RampTrial f.l f.β f.Z f.b t)

theorem zero (hc : CompleteUnit R) (z : a.endpoint) :
    Late (fun i => ((a.regime hc).f i).Zero) :=
  z.imp (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩)

theorem correction (hc : CompleteUnit R) {P : R} (p : a.B*P=1) :
    65536*P*a.D^2*(a.q+a.w-a.α^2) ≤ 81*a.Δ^4 ∧
    (a.endpoint → 262144*P*a.D^2*(a.q+a.w-a.α^2) ≤ 243*a.Δ^4) := by
  have h := (a.regime hc).correction hc p
  exact ⟨h.1,fun z => h.2 (a.zero hc z)⟩

theorem midpoint (hc : CompleteUnit R) {P ξ : R} (p : a.B*P=1) (side : 16*P=ξ ∨ 8*P=ξ)
    (d : 1 ≤ 6*a.D) (g : 1 ≤ 320*(a.q+a.w-a.α^2)) :
    16*ξ ≤ 3645*a.Δ^4 ∧ (a.endpoint → 64*ξ ≤ 10935*a.Δ^4) := by
  have h := (a.regime hc).midpoint hc p side d g
  exact ⟨h.1,fun z => h.2 (a.zero hc z)⟩

#print axioms correction
#print axioms midpoint
end PhysicalLimit
end Correct
