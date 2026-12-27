import FineProduct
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

structure Budget (n k : Nat) (σ : R) : Prop where
  pos : 0<σ
  large : 2≤(n:R)
  fit : k≤n
  small : 10^50*σ*(n:R)≤1
  exp : 1≤(2:R)^n*σ^30

namespace Budget
variable (b₀ : Budget n k σ)
include b₀

theorem tiny : 10^50*σ≤1 := by
  have :=mul_le_mul_of_nonneg_left b₀.large (le_of_lt b₀.pos)
  have :=b₀.small;grind

theorem under : σ≤1 := by have :=b₀.tiny;grind

theorem sn : 10000*σ*(n:R)≤1 := by
  have :=mul_nonneg (le_of_lt b₀.pos) (cast_nn (R:=R) n)
  have :=b₀.small;grind

theorem sk : 10000*σ*(k:R)≤1 := by
  have :=mul_le_mul_of_nonneg_left
    (natCast_le_natCast_of_le (R:=R) k n b₀.fit) (le_of_lt b₀.pos)
  have :=b₀.sn;grind

theorem kn : 0≤σ*(k:R) := mul_nonneg (le_of_lt b₀.pos) (cast_nn k)

theorem fee : (k:R)*σ^4≤1 := by
  have :=mul_le_mul_of_nonneg_right b₀.sk (le_of_lt (power_pos b₀.pos 3))
  have :=DiskProof.powWeak (le_of_lt b₀.pos) b₀.under 3;grind

theorem cost : 64*(σ^3*(2*(k:R)*(n:R)))≤1 := by
  have v:=mulWeak (mul_nonneg (show 0≤(10000:R) by grind) b₀.kn)
    (mul_nonneg (show 0≤(10000:R) by grind)
      (mul_nonneg (le_of_lt b₀.pos) (cast_nn (R:=R) n)))
    (show 10000*(σ*(k:R))≤1 by have :=b₀.sk;grind)
    (show 10000*(σ*(n:R))≤1 by have :=b₀.sn;grind)
  have :=mul_le_mul_of_nonneg_left v (le_of_lt b₀.pos)
  have :=b₀.under;grind

theorem positive : 0<n := by
  cases n with
  | zero => have h:=b₀.large;rw [Semiring.natCast_zero] at h;grind
  | succ n => omega
end Budget
#print axioms Budget.cost
end Fine

end Optical.Taper
