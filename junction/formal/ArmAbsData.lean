import ClearCoeff
import Taylor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

def conv (f g : Nat → R) (n : Nat) := Moments.partialSum (fun i => f i*g (n-i)) (n+1)
def odd (q:R) (i:Nat) := q^(2*i+1)*(Tower.fac (2*i+1))⁻¹
def den (q p:R) (i:Nat) := Clear.coeffs q i + Clear.coeffs p i
def diff (q p:R) (i:Nat) := Clear.coeffs q i - Clear.coeffs p i
def up (q p:R) (i:Nat) := odd q i + odd p i
def down (q p:R) (i:Nat) := odd q i - odd p i

structure Data (f : R → R) where
  q : R
  p : R
  a : Nat → R
  P : Nat → R
  H : Nat → R
  J : Nat → R
  W : Nat → R
  A : R → R
  B : R → R
  qp : 0<q
  lo : -q≤p
  hi : p≤q
  ea : Entire a
  eb : Entire (den q p)
  ra : Represents a A
  rb : Represents (den q p) B
  ratio : ∀ x,0<x → A x=f x*B x
  pos : ∀ i,0<P i ∧ 0≤H i ∧ 0≤J i ∧ 0≤W i
  numerator : ∀ i,a i=conv P (den q p) i+conv H (up q p) i+conv J (down q p) i+conv W (diff q p) i

end ArmAbs
