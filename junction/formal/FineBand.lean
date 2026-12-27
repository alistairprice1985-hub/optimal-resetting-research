import FineFlat
import FineScale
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

theorem pdrop (p₀ : 0<σ) (i₀ : σ≤1) (v : j≤n) : σ^n≤σ^j := by
  induction v with
  | refl => exact le_refl _
  | @step j h ih =>
    have :=mul_le_mul_of_nonneg_left i₀ (le_of_lt (power_pos p₀ j))
    rw [Semiring.pow_succ];grind

namespace Budget
variable (w₀ : Budget n k σ)
include w₀
theorem expand (q : 2≤(n:R)) :
    σ^30*(6+8*(n:R))*(n:R)^2≤σ^10 := by
  have a:=mul_nonneg (le_of_lt w₀.pos) (cast_nn (R:=R) n)
  have h:=DiskProof.powWeak (show 0≤10000*σ*(n:R) by grind) w₀.sn 3
  have t:=power_pos w₀.pos 27
  have l:=mul_le_mul_of_nonneg_right h (le_of_lt t)
  have v:=mul_le_mul_of_nonneg_left (show 6+8*(n:R)≤10000^3*(n:R) by grind)
    (mul_nonneg (le_of_lt (power_pos w₀.pos 30)) (sq_nonneg (a:=(n:R))))
  apply le_trans _ (pdrop w₀.pos w₀.under (by decide : 10≤27))
  grind (ematch := 0)

theorem error (b₀ : 0<z) (r : 48*e*(8:R)^n≤z) : e≤z*σ^10 := by
  have t:=DiskProof.powWeak (show (0:R)≤2 by grind) (show (2:R)≤8 by grind) n
  have :=mul_le_mul_of_nonneg_left w₀.exp (le_of_lt b₀)
  apply (mul_le_mul_iff_of_pos_right (power_pos (show (0:R)<8 by grind) n)).mp
  have :=mulWeak (le_of_lt (power_pos (show (0:R)<2 by grind) n))
    (le_of_lt (power_pos w₀.pos 30)) t (pdrop w₀.pos w₀.under (by decide : 10≤30))
  have i:=mul_le_mul_of_nonneg_left this (le_of_lt b₀)
  grind (ematch := 0)
end Budget

theorem top (w₀ : Budget n k σ) (m : Base S n z g p) (s : S y) (a₀ : Arc (n:R) y)
    (b₀ : 0<z) (t₀ : y^n≤σ^30) : g y-read p (2*n) y≤z*σ^10 := by
  have i:=le_of_lt (show 0<1-y by have :=a₀.hi;grind)
  have j:=mul_le_mul_of_nonneg_right (m.upper _ s a₀.lo) (sq_nonneg (a:=(n:R)))
  have :=mul_le_mul_of_nonneg_left (DiskProof.powWeak zero_le_one a₀.weight 2)
    (le_of_lt (mul_pos b₀ (power_pos w₀.pos 10)))
  have h:=mul_le_mul_of_nonneg_left (w₀.expand w₀.large) (le_of_lt b₀)
  have v:=mul_le_mul_of_nonneg_right t₀
    (mul_nonneg (mul_nonneg (le_of_lt b₀)
      (show 0≤6+8*(n:R) by have :=w₀.large;grind)) (sq_nonneg (a:=(n:R))))
  apply (mul_le_mul_iff_of_pos_left (power_pos (show 0<(n:R)*(1-y) by
    have :=a₀.weight;grind) 2)).mp
  grind (ematch := 0)
#print axioms top
end Fine

end Optical.Taper
