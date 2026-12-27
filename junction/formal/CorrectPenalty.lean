import CorrectNormalize
import CorrectPicture
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {τ A E W : R}

theorem penalty (np : 0 < n) (kp : 0 < K) (q : 0 < τ)
    (u : b*(n-τ*n) ≤ 3*K*(A+((τ*n)⁻¹-n⁻¹))) (i : A ≤ W) :
    b*(1-τ) ≤ 3*K*n⁻¹*(W+τ⁻¹*n⁻¹) := by
  have hp := inv_pos_iff.mpr np
  have nj := Field.mul_inv_cancel (a:=n) (by grind)
  have tj := Field.mul_inv_cancel (a:=τ) (by grind)
  have e : (τ*n)⁻¹=τ⁻¹*n⁻¹ := by
    have a := Field.mul_inv_cancel (a:=τ*n) (by have := mul_pos q np; grind)
    have h : τ*n*(τ⁻¹*n⁻¹)=1 := by rw [show τ*n*(τ⁻¹*n⁻¹)=τ*τ⁻¹*(n*n⁻¹) by grind,tj,nj]; grind
    apply le_antisymm
    all_goals apply (mul_le_mul_iff_of_pos_left (mul_pos q np)).mp
    all_goals rw [a,h]; exact le_refl _
  rw [e] at u
  have k := mul_le_mul_of_nonneg_left u (le_of_lt hp)
  have := mul_le_mul_of_nonneg_left (show A+(τ⁻¹*n⁻¹-n⁻¹) ≤ W+τ⁻¹*n⁻¹ by grind)
    (le_of_lt (mul_pos (show 0 < 3*K by grind) hp))
  have h : n⁻¹*(b*(n-τ*n)) = b*(1-τ) := by
    rw [show n⁻¹*(b*(n-τ*n))=n*n⁻¹*(b*(1-τ)) by grind,nj]; grind
  grind

theorem slopeCap (h : b=t*t) (k : t*u=e) (w : b*E ≤ 2) :
    e^2*E ≤ 2*u^2 := by
  have := mul_le_mul_of_nonneg_left w (sq_nonneg (a:=u))
  rw [h] at this
  rw [←k]
  grind
#print axioms penalty
end Correct
