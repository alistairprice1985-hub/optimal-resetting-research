import FixedTaperData
import Growth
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

/-- All geometric and contrast costs on the two physical branches.
The optical grid and the choice of the marked rates are still free. -/
structure Frame (E₀ : R → R) (rev : Bool) (n : Nat) (b c L₁ L₂ K : R) : Prop where
  data : ∃ (a g e₀ H s₀ D d₀ t h B₀ d s B L κ₁ κ₂ q : R),
    Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b ∧
    1≤q ∧ 1≤2*g*q ∧ first rev b (b*c)*g*κ₁=1 ∧ last rev b (b*c)*a*κ₂=1 ∧
    1≤2*κ₁ ∧ 1≤2*κ₂ ∧ 16≤B*(E₀ (-2*s))^2 ∧
    (128*(E₀ (2*s)-1)≤e₀ ∨ e₀=1) ∧
    e₀≤128*(κ₁*first rev L₁ L₂-(E₀ (2*s)-1)) ∧
    e₀≤128*(κ₂*last rev L₁ L₂-(E₀ (2*s)-1)) ∧
    8192*B*κ₁^2≤K ∧ 8192*q*B*κ₂^2≤e₀*K

end Optical.Taper.Fixed
