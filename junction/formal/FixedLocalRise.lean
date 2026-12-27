import FixedLocalRead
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

theorem localLoad (A : ShortArm G₀ κ X B K e₀ mode) (kp : 1≤2*κ)
    (p₀ : Deck (2*n) (64*z) p) (bp : 0<B)
    (hr : 0<r) (one : 1≤x) (small : e₀*x≤1) (u : B*r=x^2-1) :
    4*e₀*B≤(A.solver p p₀).model.rho r := by
  have h:=A.low p p₀ x r one small (le_of_lt hr) (by grind)
  have j:=mul_le_mul_of_nonneg_left h (le_of_lt A.kp)
  have v:=A.report p p₀ r
  have i:=mul_le_mul_of_nonneg_right kp (le_of_lt (mul_pos (mul_pos A.ep bp) hr))
  rw [←u] at j
  apply (mul_le_mul_iff_of_pos_right hr).mp
  grind

theorem upperWins (p : 0<Z) (q : Z≤1) (bp : 0<B) (start : M₀ 0 < B)
    (high : B≤Z*M₀ r) : M₀ 0 < M₀ r := by
  have pos:0<M₀ r:=(mul_lt_mul_iff_of_pos_left p).mp (by grind)
  have :=mul_le_mul_of_nonneg_right q (le_of_lt pos)
  grind

#print axioms localLoad

end Optical.Taper.Fixed
