import VaporFar
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem vaporCost (δ : R) (hk : 0<K) (μ ω : Nat → R)
    (V : R → YLow.Jet R) (n : Nat) :
    K⁻¹*(reduced μ ω K V n (K⁻¹*(32*δ))).v=
      K⁻¹*(V (K⁻¹*(32*δ))).v-chunk μ ω n 0 (32*δ) := by
  have e := Field.mul_inv_cancel (a:=K) (by grind)
  dsimp only [reduced]
  rw [←Semiring.mul_assoc K K⁻¹,e,Semiring.one_mul]
  grind

theorem vaporUnion {m l : R} {v q : C R}
    (mn : 0≤M) (tn : 0≤m) (an : 0≤l)
    (g : mag z≤2*M*m) (b : mag v≤M) (e : mag q≤6*(l-m)) :
    mag (z+v*q)≤2^3*M*l := by
  apply le_trans (magAdd _ _)
  rw [magMul]
  have a := mul_le_mul_of_nonneg_right b (magNN q)
  have t := mul_le_mul_of_nonneg_left e mn
  have i := mul_nonneg mn tn
  have j := mul_nonneg mn an
  grind

theorem vaporIdentity {v : C R} {e : R} (h : z*real x=v+real e) :
    z*real y=v+z*real (y-x)+real e := by
  rw [show z*real y=z*real x+z*real (y-x) by apply Bridge.ext <;> simp <;> grind,h]
  apply Bridge.ext <;> simp <;> grind
#print axioms vaporUnion
end Prism.Backdrop
