import CorrectRigidity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- The parameter η is b*j in the manuscript. The length is ε⁴ scaled,
KL²=S²+εΔᵢ. No convergence hypotheses on the spectral parameters. -/
structure Run (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Resolved R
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
  nu : Lim (fun i => (f i).ν) 1
  dLim : Lim (fun i => (f i).D) D
  gain : Lim (fun i => (f i).d) d
  eta : Lim ηi η
  wLim : Lim (fun i => (f i).w) w
  cLim : Lim (fun i => (f i).C) C
  etaPos : 0 < η
  dp : 0 < D
  gainPos : 0 < d

namespace Run
variable (a : Run R)
theorem lp : 0 < a.ℓ := by have := a.sp;have := a.ratio;grind

theorem sLim : Lim (fun i => (a.f i).scaled) a.S := by
  intro d p
  apply ((a.eLim.mul a.lim) _ (mul_pos a.sp p)).imp
  intro i h
  have := a.len i
  have := a.sp
  have j := (a.f i).massRange
  have l := mul_pos (lt_of_lt_of_le j.1 j.2) p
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

theorem moments :
    Lim (fun i => (a.f i).A 1) a.α ∧ Lim (fun i => (a.f i).p) a.α := by
  have s (d : R) (p : 0 < d) := a.sLim.sq.up (show a.S^2<a.S^2+d by grind)
  have := a.initial
  constructor
  all_goals
    intro d p
    apply (s d p).imp
    intro i h
    have := a.controls i
    have := sq_nonneg (a:=4*(a.f i).ell-3*(a.f i).scaled)
    unfold DiskProof.Close
    grind

theorem mass : Lim (fun i => (a.f i).ell) a.ℓ := by
  intro d p
  obtain ⟨j,jp,jd,_⟩ := smaller p p
  obtain ⟨w,wp,l₁,l₂⟩ := smaller jp (show 0<d-j by grind)
  have u := mul_pos wp wp
  apply ((a.sLim w wp).and (a.sLim.sq.up (show a.S^2<a.S^2+w^2 by grind))).imp
  intro i h
  have := a.controls i
  have := a.initial
  have := a.ratio
  let x := 4*(a.f i).ell-3*(a.f i).scaled
  have l : x^2 < 9*w^2 := by unfold x;grind
  have v : -3*w < x ∧ x < 3*w := by
    have z := sq_nonneg (a:=x-3*w)
    have y := sq_nonneg (a:=x+3*w)
    constructor <;> apply (mul_lt_mul_iff_of_pos_left wp).mp <;> grind
  unfold x at v
  unfold DiskProof.Close at *
  grind

theorem norm : Lim (fun i => (a.f i).L) (a.S*a.ℓ) :=
  (a.sLim.mul a.mass).congr (fun i => (a.f i).norm.symm) rfl

theorem bLim : Lim (fun i => (a.f i).B) (a.η*a.ℓ)⁻¹ := by
  have h := a.eta.mul a.mass
  have p := mul_pos a.etaPos a.lp
  apply (h.apply h (DiskProof.Cont.real.inv p)).congr _ rfl
  intro i
  have j := a.normal i
  have k : a.ηi i*(a.f i).ell ≠ 0 := by intro z;rw [z] at j;grind
  have r := Field.mul_inv_cancel k
  rw [←Semiring.one_mul ((a.ηi i*(a.f i).ell)⁻¹),←j,Semiring.mul_assoc,r,Semiring.mul_one]

#print axioms mass
#print axioms bLim
end Run
end Correct
