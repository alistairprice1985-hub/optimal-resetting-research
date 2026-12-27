import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}

def num (a d p : R) (k : Nat) :=
  3*(a+1)^k+(d+1)^k+(d+p)^k-(a+p)^k-2*(a^k+d^k)
def den (a d : R) (k : Nat) :=
  2*(k:R)*((k:R)-1)*(a^(k-2)+d^(k-2))
def ratio (a d p : R) (k : Nat) := num a d p k / den a d k
end Reflect
