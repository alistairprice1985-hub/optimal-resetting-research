import DepthRate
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
namespace Depth
variable {qs : List R}

theorem factorBound (l : patch y) (m : 1<x) (b : 1≤s) (c : 1≤a)
    (j : B*r=x^2-1) : B*r≤4*bottom y x s a := by
  have i : 0≤x-1:=by grind
  have :=mul_le_mul_of_nonneg_left c i
  have u : x≤base x s a:=by unfold base;grind
  unfold patch at l
  have :=normSides y
  have f:=mulWeak (show 0≤x by grind) (show 0≤(1:R) by grind) u (show 1≤2*(1+y) by grind)
  have :=mul_le_mul_of_nonneg_left (show x+1≤4*(base x s a*(1+y)) by grind) i
  unfold bottom;grind

theorem modulus (i : 0<r) (b₀ : 0<B) (p : 0<t) (g : 1≤12*α) (b₁ : B*r≤4*a)
    (b₂ : r*(b*M-B)=a*x) (v : 0≤y) (u : t*α*y≤16*x) :
    B*t*y ≤ 768*(b*M-B) := by
  have j:=mul_le_mul_of_nonneg_left g (mul_nonneg (le_of_lt p) v)
  have q : t*y≤192*x:=by grind
  have z:=mulWeak (le_of_lt (mul_pos b₀ i)) (mul_nonneg (le_of_lt p) v) b₁ q
  apply (mul_le_mul_iff_of_pos_left i).mp
  grind (ematch := 0)
#print axioms modulus
end Depth

end Optical.Taper
