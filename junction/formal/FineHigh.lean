import FineWall
import FineSign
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

theorem high (u : Budget n k σ) (b₁ : Brouwer.Box k θ)
    (s : ∀ i,i<k → Arc (n:R) (τ i)) (r : norm y≤1) (g : Clear τ k σ θ y) :
    2*σ^6≤swing σ τ k θ y := by
  have h (j : Nat) (l : j<k) : σ^2*(θ j*basis τ k j y)≤4*basis τ k k y := by
    rcases g j l with a|a
    · rw [a];have :=basisNN τ k k y;grind
    have i:=(s j l).lower r u.pos a
    have e:=mul_le_mul_of_nonneg_right (b₁.2 j l).2 (basisNN τ k j y)
    have :=mul_le_mul_of_nonneg_left e (sq_nonneg (a:=σ))
    have :=mul_le_mul_of_nonneg_right i (basisNN τ k j y)
    rw [full l];grind (ematch := 0)
  have j:=feeTotal u (basisNN τ k k y)
    (scaledTotal (l:=fun i => θ i*basis τ k i y) h)
  unfold swing;grind
#print axioms high
end Fine

end Optical.Taper
