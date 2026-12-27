import FixedCutoff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

theorem longFloor (w₀ : Growth n H s D d t h B)
    (exp : Switch.BM.Exponential E₀) (size : E₀ (2*s)≤(n:R)) :
    16≤B*(E₀ (-2*s))^2 := by
  have z : E₀ (2*s)*E₀ (-2*s)=1 := by
    rw [←exp.add, show 2*s+ -2*s=0 by grind, exp.zero]
  have u := mulWeak (le_of_lt (exp.pos _)) (le_of_lt (exp.pos _)) size size
  have j:=sq_nonneg (a:=(n:R))
  have q : 16*(E₀ (2*s))^2≤B := by
    have :=w₀.depth; have :=w₀.broad; grind
  have v := mul_le_mul_of_nonneg_right q (sq_nonneg (a:=E₀ (-2*s)))
  rw [show 16*(E₀ (2*s))^2*(E₀ (-2*s))^2=16*(E₀ (2*s)*E₀ (-2*s))^2 by grind,z] at v
  exact le_trans (by grind) v

theorem longPay (w₀ : Growth n H s D d t h B)
    (bp : 0<b) (cost : 10^76*(n:R)^4≤K*b^2*H^2) :
    8192*B*(b⁻¹)^2≤K := by
  have l : 8192*B≤K*b^2 := by
    apply (mul_le_mul_iff_of_pos_right (power_pos (show 0<H by have := w₀.low;grind) 2)).mp
    apply le_trans _ cost
    have := w₀.cost; have := sq_nonneg (a:=(n:R)^2); grind
  apply (mul_le_mul_iff_of_pos_right (power_pos bp 2)).mp
  rw [show 8192*B*(b⁻¹)^2*b^2=8192*B*(b⁻¹*b)^2 by grind,
    Field.inv_mul_cancel (show b≠0 by grind)]
  grind

theorem longShelf (bp : 0<b) (cap : b≤1) (pos : 0<x) (shelf : x≤L) :
    1≤2*b⁻¹ ∧ 1≤128*(b⁻¹*L-(x-1)) := by
  have j : 1≤b⁻¹:=(mul_le_mul_iff_of_pos_left bp).mp (by
    rw [Field.mul_inv_cancel (show b≠0 by grind)];grind)
  have :=mul_le_mul_of_nonneg_right j (show 0≤L by grind)
  grind

#print axioms longFloor
#print axioms longPay

end Optical.Taper.Fixed
