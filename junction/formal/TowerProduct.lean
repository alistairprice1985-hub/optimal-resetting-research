import Std
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def product (b : Nat → R) (δ : R) : Nat → R → R
  | 0,_ => 1
  | d+1,x => product b δ d x * ((x+b d)*(b d+δ)⁻¹)
end Tower
