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

variable {H₁ H₂ : R}
/-- On the high-rate side the first nonconstant term of the mixed
    coefficient beats the uniform relative loss of both arms. -/
theorem highFactor (i : 0≤δ) (j : 2*δ≤1) (c : 400*δ<r) (a₀ : 12+r≤12*a) :
    1+4*δ<a*(1-δ)^2 := by
  have e:=mul_le_mul_of_nonneg_left (show 1≤4*(1-δ)^2 by
    have :=sq_nonneg (a:=1-2*δ);grind) (show 0≤r by grind)
  have := mul_le_mul_of_nonneg_right a₀ (sq_nonneg (a:=1-δ))
  have :=sq_nonneg (a:=δ)
  grind

theorem highLoss (i : 0≤δ) (j : 2*δ≤1) (c : 400*δ<r) (a₀ : 12+r≤12*a)
    (l : 1≤s) (m : 1≤v) (x₀ : 2≤x)
    (h : (x-1)*(1-δ)≤H₁) (k : (x-1)*(1-δ)≤H₂) :
    x^2-1<poly s v a H₁ H₂ := by
  have u : 0<x-1 := by grind
  have p := mul_pos u (show 0<1-δ by grind)
  have b:=polyMono (show 0≤s by grind) (show 0≤v by grind) (show 0≤a by grind)
    (le_of_lt p) (le_of_lt p) h k
  have d := mul_lt_mul_of_pos_right (highFactor i j c a₀) (mul_pos u u)
  have y := mul_le_mul_of_nonneg_right l (le_of_lt p)
  have z := mul_le_mul_of_nonneg_right m (le_of_lt p)
  have :=mul_nonneg (mul_nonneg i (le_of_lt u)) (show 0≤x-2 by grind)
  have :=mul_nonneg i (le_of_lt u)
  unfold poly at b ⊢;grind

theorem exceeds (i : 0≤δ) (j : 2*δ≤1) (c : 400*δ<r) (a₀ : 12+r≤12*a)
    (l : 1≤s) (m : 1≤v) (x₀ : 2≤x)
    (h : (x-1)*(1-δ)≤H₁) (k : (x-1)*(1-δ)≤H₂)
    (r₀ : B*r=x^2-1)
    (w₀ : poly s v a H₁ H₂≤b*r*M) : B<b*M := by
  apply (mul_lt_mul_iff_of_pos_right (show 0<r by grind)).mp
  have :=highLoss i j c a₀ l m x₀ h k
  grind

#print axioms highLoss

end Optical.Taper
