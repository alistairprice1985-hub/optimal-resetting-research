import CorrectWide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- The parameter η is b*j in the manuscript. The length is ε⁴ scaled,
KL²=S²+εΔᵢ. No convergence hypotheses on the spectral parameters. -/
structure Sequence (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Wide R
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

namespace Sequence
variable (a : Sequence R)
theorem lp : 0 < a.ℓ := by have := a.sp;have := a.ratio;grind

theorem sLim : Lim (fun i => (a.f i).scaled) a.S := by
  intro d p
  apply ((a.eLim.mul a.lim) _ (mul_pos a.sp p)).imp
  intro i h
  have := a.len i
  have := a.sp
  have j : 0 < (a.f i).scaled := by
    apply (mul_lt_mul_iff_of_pos_left (a.f i).ep4).mp
    rw [←(a.f i).length,Semiring.mul_zero]
    exact (a.f i).seg.len
  have l := mul_pos (j) p
  have v : 0 < (a.f i).scaled+a.S := by grind
  unfold DiskProof.Close at *
  constructor <;> apply (mul_lt_mul_iff_of_pos_left v).mp <;> grind

theorem controls (i : Nat) :
    8*(a.f i).H ≤ 3*a.Δi i ∧ a.α ≤ (a.f i).A 1 ∧ (a.f i).A 1 ≤ (a.f i).p ∧
    24*(a.f i).p+(4*(a.f i).ell-3*(a.f i).scaled)^2 ≤ 9*(a.f i).scaled^2 := by
  have l := (a.f i).momentBound
  have j := (a.f i).physical.excess
  rw [(a.f i).series.at0.2] at j
  have := a.initial
  have := a.base i
  have := a.len i
  have := sq_nonneg (a:=4*(a.f i).ell-3*(a.f i).scaled)
  have := mul_pos (a.f i).ep (a.f i).hp
  refine ⟨?_,a.base i,by grind,l⟩
  apply (mul_le_mul_iff_of_pos_left (a.f i).ep).mp
  grind

theorem low (hc : CompleteUnit R) : Lim (fun i => (a.f i).p*(a.f i).b) 0 := by
  have m := (((a.sLim.sq.mul a.eLim).mul a.cLim).mul a.lim)
  intro d dp
  apply (m.up (show a.S^2*0*a.C*a.Δ<d by grind)).imp
  intro i h
  let f := a.f i
  have p : f.p≤f.scaled^2 := by
    have := f.momentBound
    have := sq_nonneg (a:=4*f.ell-3*f.scaled)
    have := sq_nonneg (a:=f.scaled)
    grind
  have t : 8*f.H ≤ 3*a.Δi i := (a.controls i).1
  have u : f.H ≤ a.Δi i := by have := f.hp;grind
  have b : 0 < f.b := lt_of_le_of_lt f.pic.lo f.pic.lt
  have v := mul_le_mul_of_nonneg_left u
    (mul_nonneg (le_of_lt f.ep) (le_trans zero_le_one f.cp))
  have r := YLow.product (le_of_lt f.physical.arm.hp) (le_of_lt b) p
    (le_trans (f.broad hc) v)
  have j := f.up
  change DiskProof.Close 0 d (f.p*f.b)
  change f.scaled^2*f.e*f.C*a.Δi i<d at h
  unfold DiskProof.Close
  grind

theorem small (hc : CompleteUnit R) : Late (fun i => 4*(a.f i).p*(a.f i).b ≤ 1) :=
  (((Lim.const 4).mul (a.low hc)).up (show (4:R)*0<1 by grind)).imp (fun _ h => by grind)

theorem nu (hc : CompleteUnit R) : Lim (fun i => (1+(a.f i).p*(a.f i).b)⁻¹) 1 := by
  have h := (Lim.const 1).add (a.low hc)
  apply (h.apply h (DiskProof.Cont.real.inv (show (0:R)<1+0 by grind))).congr (fun _ => rfl)
  have := Field.inv_mul_cancel (a:=(1:R)+0) (by grind)
  grind

def run (hc : CompleteUnit R) (σ : Nat → Nat) (k : Cofinal σ)
    (j : ∀ i, 4*(a.f (σ i)).p*(a.f (σ i)).b ≤ 1) : Run R where
  f i := (a.f (σ i)).resolved (j i)
  Δi i := a.Δi (σ i)
  ηi i := a.ηi (σ i)
  Δ := a.Δ
  D := a.D
  d := a.d
  S := a.S
  η := a.η
  ℓ := a.ℓ
  α := a.α
  w := a.w
  C := a.C
  sp := a.sp
  ratio := a.ratio
  initial := a.initial
  len i := a.len (σ i)
  base i := a.base (σ i)
  normal i := a.normal (σ i)
  eLim := a.eLim.pick k
  lim := a.lim.pick k
  nu := (a.nu hc).pick k
  dLim := a.dLim.pick k
  gain := a.gain.pick k
  eta := a.eta.pick k
  wLim := a.wLim.pick k
  cLim := a.cLim.pick k
  etaPos := a.etaPos
  dp := a.dp
  gainPos := a.gainPos
def endpoint := Late (fun i => let f := a.f i
  f.a=0 ∧ (∀ x, Within f.n x → f.β x ≤ 1) ∧ Quadratic f.l ∧
  ∀ t, 0 < t → t ≤ f.n → RampTrial f.l f.β f.Z f.b t)


theorem correction (hc : CompleteUnit R) {g : R} (h : 45*g ≤ 45*a.w+a.ℓ^4) :
    65536*(a.η*a.ℓ)*a.D^2*g ≤ 81*a.Δ^4 ∧
    (a.endpoint → 262144*(a.η*a.ℓ)*a.D^2*g ≤ 243*a.Δ^4) := by
  obtain ⟨n,z⟩ := a.small hc
  have k : Cofinal (fun i => i+n) := fun i => by change i ≤ i+n; omega
  have c := (a.run hc _ k (fun i => z (i+n) (by omega))).correction hc h
  exact ⟨c.1,fun e => c.2 (Late.pick e k)⟩

theorem midpoint (hc : CompleteUnit R) {ξ : R} (side : 16*(a.η*a.ℓ)=ξ ∨ 8*(a.η*a.ℓ)=ξ)
    (d : 1 ≤ 6*a.D) (g : 45 ≤ 320*(45*a.w+a.ℓ^4)) :
    16*ξ ≤ 3645*a.Δ^4 ∧ (a.endpoint → 64*ξ ≤ 10935*a.Δ^4) := by
  obtain ⟨n,z⟩ := a.small hc
  have k : Cofinal (fun i => i+n) := fun i => by change i ≤ i+n; omega
  have c := (a.run hc _ k (fun i => z (i+n) (by omega))).midpoint hc side d g
  exact ⟨c.1,fun e => c.2 (Late.pick e k)⟩

#print axioms correction
#print axioms midpoint
end Sequence
end Correct
