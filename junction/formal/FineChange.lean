import TaperDelta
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

theorem difference (x s v a i h ξ : R) :
    Taper.change x s v a i h ξ=(h-i)*base x s a+(ξ-(x-1))*(v+a*h) := by
  unfold Taper.change Taper.poly base;grind

theorem limit (i : 0≤x) (z : 0≤η) (l : 0≤h) (a₀ : 0≤a)
    (m : 1≤s) (v₀ : 1≤v) (v₁ : v≤2)
    (q : h≤3*x) (u : h-b≤η*x) (w : ξ-x≤η*x) :
    (h-b)*(s+x*a)+(ξ-x)*(v+a*h)≤4*η*x*(s+x*a) := by
  have e:=mul_nonneg i a₀
  have t:=mul_nonneg a₀ l
  have j:=mul_le_mul_of_nonneg_left q a₀
  have :=mul_le_mul_of_nonneg_right u (show 0≤s+x*a by grind)
  have :=mul_le_mul_of_nonneg_right w (show 0≤v+a*h by grind)
  have :=mul_le_mul_of_nonneg_left (show v+a*h≤3*(s+x*a) by grind) (mul_nonneg z i)
  grind (ematch := 0)

theorem twoArms (i : 2≤x) (j : 0≤y) (z : 0≤ε) (z₁ : 200*ε≤1)
    (l : 0≤h) (a₀ : 1≤a) (m : 1≤s) (v₀ : 1≤v) (v₁ : v≤2)
    (g : b≤2*(x-1)) (u : h-b≤97*x*ε) (w : ξ-(x-1)≤97*x*ε) :
    error y x s v a b h ξ≤800*ε := by
  have r : 0≤x-1:=by grind
  have :=mul_le_mul_of_nonneg_right (show 97*x≤200*(x-1) by grind) z
  have :=mul_le_mul_of_nonneg_right z₁ r
  have d:=limit r (show 0≤200*ε by grind) l (show 0≤a by grind) m v₀ v₁
    (by grind) (b:=b) (by grind) (ξ:=ξ) (by grind)
  have t:=bottomPos (by grind : -1<y) (by grind : 1<x) (by grind : 0<s) (by grind : 0≤a)
  apply (mul_le_mul_iff_of_pos_right t).mp
  rw [errorEq t,difference]
  have c:=mul_nonneg r (show 0≤a by grind)
  have :=mul_le_mul_of_nonneg_left (show 1≤1+y by grind) (mul_nonneg
    (mul_nonneg (show 0≤800*ε by grind) r) (show 0≤s+(x-1)*a by grind))
  unfold bottom base;grind (ematch := 0)
#print axioms twoArms
end Fine

end Optical.Taper
