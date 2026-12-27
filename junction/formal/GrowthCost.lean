import GrowthFit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Growth
variable (w₀ : Growth n H s D d t h B)
include w₀

/-- The rescaling of both arms fits in the specified contrast. -/
theorem transfer (bp : 0<b) (cost : 10^76*(n:R)^4≤K*b^2*H^2) :
    (b⁻¹)^2*(1024*B)≤K := by
  have l : 1024*B≤K*b^2 := by
    apply (mul_le_mul_iff_of_pos_right (power_pos (show 0<H by have := w₀.low;grind) 2)).mp
    apply le_trans _ cost
    have := w₀.cost; have := sq_nonneg (a:=(n:R)^2); grind
  apply (mul_le_mul_iff_of_pos_right (power_pos bp 2)).mp
  rw [show (b⁻¹)^2*(1024*B)*b^2=1024*B*(b⁻¹*b)^2 by grind,
    Field.inv_mul_cancel (show b≠0 by grind)]
  grind

theorem transferDiv (bp : 0<b) (cost : 10^76*(n:R)^4/H^2/b^2≤K) :
    (b⁻¹)^2*(1024*B)≤K := by
  apply w₀.transfer bp
  have v : 0<H^2 := power_pos (by have := w₀.low; grind) _
  have u := power_pos bp 2
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv] at cost
  have m := mul_le_mul_of_nonneg_right cost (le_of_lt u)
  rw [Semiring.mul_assoc _ ((b^2)⁻¹),Field.inv_mul_cancel (show b^2≠0 by grind),
    Semiring.mul_one] at m
  have z := mul_le_mul_of_nonneg_right m (le_of_lt v)
  rw [Semiring.mul_assoc _ ((H^2)⁻¹),Field.inv_mul_cancel (show H^2≠0 by grind),
    Semiring.mul_one] at z
  exact z
#print axioms transferDiv
end Growth
end Optical.Taper
