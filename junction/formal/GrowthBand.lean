import TaperCancellation
import TaperWindow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

def band (d : R) (n : Nat) (y : R) :=
  -1<y ∧ y<1 ∧ d*lessY y<plusY y ∧ plusY y ≤ 10000*(n:R)*lessY y

theorem patch_band (nn : 1≤(n:R)) (small : 32*d≤1) (p : patch y) :
    band d n y := by
  unfold patch at p
  have := normSides y
  have u : 0≤1-y := by grind
  have := mul_le_mul_of_nonneg_right nn u
  have := mul_le_mul_of_nonneg_right small u
  unfold band lessY plusY; grind

end Optical.Taper
