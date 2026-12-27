import FixedShort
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

/-- No extrapolation to the zero rate. Both ends have the lower
material cost, and the larger level is recorded explicitly. -/
structure LocalFrame (E₀ : R → R) (n : Nat) (b c L₁ L₂ K X : R) : Prop where
  data : ∃ (a g e₀ H s₀ D d₀ t h B₀ d s B L κ₁ κ₂ : R),
    Setup false n a g e₀ H s₀ D d₀ t h B₀ d s B L b ∧
    b*g*κ₁=1 ∧ b*c*a*κ₂=1 ∧
    1≤2*κ₁ ∧ 1≤2*κ₂ ∧ 16≤B*(E₀ (-2*s))^2 ∧
    128*(E₀ (2*s)-1)≤e₀ ∧
    e₀≤128*(κ₁*L₁-(E₀ (2*s)-1)) ∧
    e₀≤128*(κ₂*L₂-(E₀ (2*s)-1)) ∧
    8192*B*κ₁^2≤K ∧ 8192*B*κ₂^2≤K ∧ B*X^2=64*10^96*(n:R)^4
    ∧ 2*g=1 ∧ 10^14*e₀=X

theorem localPrice (xp : 0<X) (bc : 0<b*c) (p : 0<κ)
    (u : b*c*κ≤2) (size : B*X^2=64*10^96*(n:R)^4)
    (cost : 10^120*(n:R)^4≤K*(b*c)^2*X^2) :
    8192*B*κ^2≤K := by
  have j := power_pos xp 2
  have big := sq_nonneg (a:=(n:R)^2)
  have nn : 0≤B*X^2 := by grind
  have v := DiskProof.powWeak (le_of_lt (mul_pos bc p)) u 2
  have m := mul_le_mul_of_nonneg_left v nn
  apply (mul_le_mul_iff_of_pos_right (mul_pos (power_pos bc 2) j)).mp
  grind

#print axioms localPrice

end Optical.Taper.Fixed
