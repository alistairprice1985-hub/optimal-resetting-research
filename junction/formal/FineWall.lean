import FineFamily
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

open Brouwer (Box)

def Clear (τ : Nat → R) (k : Nat) (σ : R) (θ : Nat → R) (y : R) :=
  ∀ i,i<k → θ i=0 ∨ σ≤norm (y-τ i)

theorem scaledTotal (s : ∀ j,j<k → a*l j≤b) : a*total k l≤(k:R)*b := by
  induction k with
  | zero => rw [total,Semiring.natCast_zero];grind
  | succ k ih =>
    rw [total,Semiring.natCast_succ]
    have :=ih (fun j z => s j (by omega)); have :=s k (by omega);grind

theorem Arc.lower (q : Arc D a) (r : norm y≤1) (t : 0<σ) (b₁ : σ≤norm (y-a)) :
    σ^2≤4*factor a y^2 := by
  have l:=normSides y
  have d : norm (1-a*y)≤2 := by
    have :=mul_le_mul_of_nonneg_left l.1 q.lo
    have :=mulWeak q.lo (normNN _) (le_of_lt q.hi) r
    rw [normPos (le_of_lt (q.den (by grind : y≤1)).1)];grind
  rw [←q.eq (show y≤1 by grind),normMul] at b₁
  have :=mul_le_mul_of_nonneg_left d (normNN (factor a y))
  have e:=mulWeak (le_of_lt t) (le_of_lt t)
    (show σ≤2*norm (factor a y) by grind) (show σ≤2*norm (factor a y) by grind)
  by_cases g : 0≤factor a y
  · rw [normPos g] at e;grind
  rw [normNeg (by grind)] at e;grind

theorem feeTotal (h : Budget n k σ) (i : 0≤a) (j : σ^2*x≤(k:R)*(4*a)) :
    σ^4*x≤a := by
  have :=mul_le_mul_of_nonneg_left j (sq_nonneg (a:=σ))
  have q:=mul_le_mul_of_nonneg_left h.sk (le_of_lt h.pos)
  have :=mul_le_mul_of_nonneg_left (show 4*σ^2*(k:R)≤1 by
    have :=h.under;have :=mul_nonneg (sq_nonneg (a:=σ)) (cast_nn (R:=R) k);grind) i
  grind (ematch := 0)
#print axioms feeTotal
end Fine

end Optical.Taper
