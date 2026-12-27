import ReflectCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short

theorem denPos (ap : 0<a) (d:R) (i:Nat) : 0<den a d (2*i+2) := by
  unfold den
  rw [show 2*i+2-2=2*i by omega,Semiring.natCast_add]
  have := cast_nn (R:=R) (2*i)
  have := power_pos ap (2*i);have := evenPos d i
  exact mul_pos (mul_pos (by grind) (by grind)) (by grind)
end Reflect
