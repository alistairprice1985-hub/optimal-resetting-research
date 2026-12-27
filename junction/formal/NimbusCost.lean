import NimbusProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
theorem nimbusCost (h : 0<δ) (p : 0<a) (i : 0≤w) :
    mag (real (w*(a+δ)⁻¹))≤512*(w*(a+32*δ)⁻¹) := by
  have t : 0<a+δ := by grind
  have s : 0<a+32*δ := by grind
  have v := le_of_lt (inv_pos_iff.mpr t)
  rw [magReal (mul_nonneg i v)]
  have c : (a+δ)⁻¹≤512*(a+32*δ)⁻¹ := by
    apply (mul_le_mul_iff_of_pos_left s).mp
    rw [show (a+32*δ)*(512*(a+32*δ)⁻¹)=512*((a+32*δ)*(a+32*δ)⁻¹) by grind,
      Field.mul_inv_cancel (by grind)]
    have y := mul_le_mul_of_nonneg_right (show a+32*δ≤512*(a+δ) by grind) v
    rw [Semiring.mul_assoc,Field.mul_inv_cancel (by grind)] at y
    grind
  have := mul_le_mul_of_nonneg_left c i
  grind

theorem nimbusAdd {Q E : C R} (h : 0<δ) (p : 0<a) (i : 0≤w)
    (e : mag E≤2^(9*n)*x) (q : mag Q≤2^(9*n)) (l : mag z≤288*δ) :
    mag (E*nimbusFactor a δ z +Q*real (w*(a+δ)⁻¹))≤2^(9*(n+1))*(x+w*(a+32*δ)⁻¹) := by
  have t := nimbusMul e (nimbusSize h p l)
  have s := nimbusMul q (nimbusCost h p i)
  rw [show 9*(n+1)=9*n+9 by omega,Semiring.pow_add,show (2:R)^9=512 by grind]
  exact le_trans (magAdd _ _) (by grind)

theorem nimbusExpand {q t : R} (p : 0<a) (h : 0<x) (w δ : R) :
    real (q*t)*nimbusFactor a δ (real x)+real q*real (w*(a+δ)⁻¹)=
    real (q*((x+a)*(a+δ)⁻¹)*(t+w*(a+x)⁻¹)) := by
  have v : (x+a)*(a+x)⁻¹=1 := by rw [show x+a=a+x by grind,Field.mul_inv_cancel (by grind)]
  rw [nimbusReal]
  apply Bridge.ext <;> simp <;> grind
#print axioms nimbusExpand
end Prism.Backdrop
