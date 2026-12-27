import CorrectSequence
import RegInverse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
structure SegmentCase (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  J : R → Jet R
  T : R → Jet R
  Y : R → Jet R
  G : R → Jet R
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
  other : R → R
  long : R
  far : Segment other long K
  dual : Solver far
  pic : Picture J dual.Z T G Y a b (e*v) (e^4*B)
  P : R → Jet R
  X : R → Jet R
  W : R → Jet R
  φ : R → Jet R
  p : R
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
  length : len=e^4*scaled
  mass : ell=e^4*sol.model.mass


noncomputable def SegmentCase.wide (f : SegmentCase R) : Wide R :=
  ⟨f.J,f.dual.Z,f.T,f.Y,f.G,f.far.mass,dar f.far.complete f.far.mass,f.far.beta,
   f.K,f.e,f.H,f.v,f.B,f.a,f.b,f.t,f.u,f.z,f.d,f.C,
   f.ep,f.hp,f.vp,f.bp,f.tp,f.root,f.scale,f.ratio,f.contrast,f.pic,f.dual.onArm f.b,
   f.P,f.X,f.W,f.φ,f.p,f.sol.model.energy 0*f.sol.model.mass⁻¹,f.sol.model.C,
   f.ν,f.D,f.w,f.phys,f.cp,f.cap,f.init,f.A,f.entire,f.series,f.wp,f.wu,
   f.density,f.len,f.scaled,f.ell,f.seg,f.sol,f.resp,f.moment,rfl,rfl,f.length,f.mass⟩

/-- The parameter η is b*j in the manuscript. The length is ε⁴ scaled,
KL²=S²+εΔᵢ. No convergence hypotheses on the spectral parameters. -/
structure Segments (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → SegmentCase R
  Δi : Nat → R
  ηi : Nat → R
  Δ : R
  D : R
  d : R
  S : R
  η : R
  ℓ : R
  α : R
  w : R
  C : R
  sp : 0 < S
  ratio : 4*ℓ=3*S
  initial : 8*α=3*S^2
  len : ∀ i, (f i).scaled^2=S^2+(f i).e*Δi i
  base : ∀ i, α ≤ (f i).A 1
  normal : ∀ i, (f i).B*(ηi i*(f i).ell)=1
  eLim : Lim (fun i => (f i).e) 0
  lim : Lim Δi Δ
  dLim : Lim (fun i => (f i).D) D
  gain : Lim (fun i => (f i).d) d
  eta : Lim ηi η
  wLim : Lim (fun i => (f i).w) w
  cLim : Lim (fun i => (f i).C) C
  etaPos : 0 < η
  dp : 0 < D
  gainPos : 0 < d

namespace Segments
variable (a : Segments R)

noncomputable def seq : Sequence R :=
  ⟨fun i => (a.f i).wide,a.Δi,a.ηi,a.Δ,a.D,a.d,a.S,a.η,a.ℓ,a.α,a.w,a.C,a.sp,
    a.ratio,a.initial,a.len,a.base,a.normal,a.eLim,a.lim,a.dLim,a.gain,a.eta,
    a.wLim,a.cLim,a.etaPos,a.dp,a.gainPos⟩

theorem endpoint (z : Late (fun i => (a.f i).a=0)) : a.seq.endpoint := by
  apply z.imp
  intro i j
  let f := a.f i
  have h : 0 ≤ f.b := le_trans f.pic.lo (le_of_lt f.pic.lt)
  exact ⟨j, fun _ hx => (f.far.betaBounds hx).2.2, Short.RI.quadratic f.far.complete f.far.mass,
    fun _ l u => f.dual.ramp h l u⟩

theorem correction (hc : CompleteUnit R) {g : R} (h : 45*g ≤ 45*a.w+a.ℓ^4) :
    65536*(a.η*a.ℓ)*a.D^2*g ≤ 81*a.Δ^4 ∧
    (Late (fun i => (a.f i).a=0) → 262144*(a.η*a.ℓ)*a.D^2*g ≤ 243*a.Δ^4) := by
  have j := a.seq.correction hc h
  exact ⟨j.1,fun e => j.2 (a.endpoint e)⟩

theorem midpoint (hc : CompleteUnit R) {ξ : R} (side : 16*(a.η*a.ℓ)=ξ ∨ 8*(a.η*a.ℓ)=ξ)
    (d : 1 ≤ 6*a.D) (g : 45 ≤ 320*(45*a.w+a.ℓ^4)) :
    16*ξ ≤ 3645*a.Δ^4 ∧ (Late (fun i => (a.f i).a=0) → 64*ξ ≤ 10935*a.Δ^4) := by
  have j := a.seq.midpoint hc side d g
  exact ⟨j.1,fun e => j.2 (a.endpoint e)⟩

#print axioms correction
#print axioms midpoint
end Segments
end Correct
