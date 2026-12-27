import FineBand
import FineHigh
import FineApprox
import FineDeck
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

variable {F₀ : Nat → Nat → R}
theorem control (u : Budget n k σ) (v : 0<z) :
    100*(z*σ^10)≤z*σ^9 := by
  have :=mul_le_mul_of_nonneg_left (show 100*σ≤1 by have :=u.tiny;grind)
    (le_of_lt (mul_pos v (power_pos u.pos 9)))
  grind

theorem upSwing (u : Budget n k σ) (v : 0<z)
    (a : -z*σ^10≤x) (g₀ : z*norm w≤8*(g y-read p (2*n) y))
    (j₀ : 32*σ^3*norm (s-b)≤norm w) (j₁ : 2*σ^6≤b) :
    z*σ^9≤g y+x+((-1)*read p (2*n) y+z*σ^3*s) := by
  have :=control u v
  have :=normSides (s-b)
  have :=normNN w
  have i:=mul_pos v (power_pos u.pos 3)
  have :=mul_le_mul_of_nonneg_left j₁ (le_of_lt i)
  have :=mul_le_mul_of_nonneg_left (show b-s≤norm (s-b) by grind) (le_of_lt i)
  have :=mul_le_mul_of_nonneg_left j₀ (le_of_lt v)
  have :=mul_nonneg (le_of_lt v) (normNN w)
  have :=power_pos u.pos 10
  have :=mul_pos v this
  grind (ematch := 0)

theorem downSwing (u : Budget n k σ) (v : 0<z)
    (a : x≤z*σ^10) (g₀ : g y-read p (2*n) y≤z*σ^10)
    (j₀ : 32*σ^3*norm (s-b)≤σ^30) (j₁ : b≤ -3*σ^6) :
    g y+x+((-1)*read p (2*n) y+z*σ^3*s)<0 := by
  have :=control u v
  have :=normSides (s-b)
  have i:=mul_pos v (power_pos u.pos 3)
  have :=mul_le_mul_of_nonneg_left j₁ (le_of_lt i)
  have :=mul_le_mul_of_nonneg_left (show s-b≤norm (s-b) by grind) (le_of_lt i)
  have :=mul_le_mul_of_nonneg_left (le_trans j₀ (pdrop u.pos u.under (by decide : 10≤30)))
    (le_of_lt v)
  have :=mul_pos v (power_pos u.pos 10)
  grind (ematch := 0)
#print axioms upSwing
#print axioms downSwing
end Fine

end Optical.Taper
