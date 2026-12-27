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
theorem nimbusUnion {E Q A : C R} (l : 0≤x) (i : mag E≤2^(9*n)*x)
    (j : mag Q≤2^(9*n)) (k : mag A≤6*(y-x)) :
    mag (E+Q*A)≤2^(10*n+4)*y := by
  have p := nimbusMul j k
  have m : 0≤y := by have := magNN A;grind
  have t := mul_nonneg (High.pow_nn (show (0:R)≤2 by grind) (9*n)) l
  have u := mul_nonneg (High.pow_nn (show (0:R)≤2 by grind) (9*n)) m
  have v := mul_le_mul_of_nonneg_right (High.pow_mono (show (1:R)≤2 by grind)
    (show 9*n+4≤10*n+4 by omega)) m
  rw [Semiring.pow_add,show (2:R)^4=16 by grind] at v
  exact le_trans (magAdd _ _) (by grind)
#print axioms nimbusUnion
end Prism.Backdrop
