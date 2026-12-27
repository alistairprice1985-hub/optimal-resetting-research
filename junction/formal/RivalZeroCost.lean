import LowBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Prism.JunctionLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K D L M X Y α β : R}
variable {F G f g ρ w w₀ w₁ w₂ : R → R}

namespace RivalZero

theorem price (p : 0<t) (top : t≤1) (k : 0<K) (l : 0<L)
    (tiny : 10^96*L<t^4) (cost : K*t^2≤10^42*B) (pos : 0<B) :
    10^20*K*L<B*t ∧ 3*(K*L)<B := by
  have h := mul_lt_mul_of_pos_left tiny k
  have j := mul_le_mul_of_nonneg_right cost (sq_nonneg (a:=t))
  have m := mul_le_mul_of_nonneg_left top (le_of_lt (mul_pos pos p))
  have n := mul_le_mul_of_nonneg_left top (le_of_lt pos)
  have := mul_pos k l
  grind

theorem cover (cost : 10^20*K*L<B*t) (p : 0<t) (k : 0<K)
    (x : 0<X) (eq : 10^14*X=L) (a : u≤L*K) (b : 4*X*B≤y) :
    4*L*u≤t*y := by
  have l : 0<L := by grind
  have m := mul_le_mul_of_nonneg_left a (le_of_lt l)
  have n := mul_lt_mul_of_pos_left cost x
  have q := mul_le_mul_of_nonneg_left b (le_of_lt p)
  have z := congrArg (fun w=>w*(K*L)) eq
  have := mul_pos x (mul_pos k l)
  grind

theorem loss (c₀ : 0<c) (c₁ : c≤1) (u₀ : 0<u) (l : 0<L)
    (p : 0<r) (x₀ : 0<x) (h : u≤(1+r*(L*u))*x)
    (cost : 4*L*u≤t*y) : 4*c*u≤4*c*x+r*t*x*y := by
  have q := mul_le_mul_of_nonneg_left h (le_of_lt c₀)
  have n := mul_le_mul_of_nonneg_left c₁ (le_of_lt (mul_pos (mul_pos p l) (mul_pos u₀ x₀)))
  have i := mul_le_mul_of_nonneg_left cost (le_of_lt (mul_pos p x₀))
  grind

theorem rise (c₀ : 0<c) (c₁ : c≤1) (u₀ : 0<u) (v₀ : 0<v) (l : 0<L)
    (p : 0<r) (t₀ : 0<t) (x₀ : 0<x) (y₀ : 0<y)
    (h : u≤(1+r*(L*u))*x) (i : v≤(1+r*(L*v))*y)
    (cost₁ : 4*L*u≤t*y) (cost₂ : 4*L*v≤t*x) :
    u+c*v<x+c*y+r*t*x*y := by
  have j := loss zero_lt_one (le_refl _) u₀ l p x₀ h cost₁
  have k := loss c₀ c₁ v₀ l p y₀ i cost₂
  have := mul_pos (mul_pos p t₀) (mul_pos x₀ y₀)
  grind

#print axioms price
#print axioms cover
#print axioms rise
end RivalZero
end Prism.JunctionLink
