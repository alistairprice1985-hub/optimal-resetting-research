import FixedReadout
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

variable (hc : CompleteUnit R) (hb : 0<b) (hl : 0<c) (unit : b+c=1)
    (path : Path b c (kernel hc σ) (kernel hc (regSuffix σ (le_of_lt hb) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)

include hc hb hl unit path id

/-- The positive rate identity does not require a comparison at zero. -/
theorem regionRead (A : EndArm G₀ κ₁ L₁ B K e₀ mode)
    (D : EndArm G₀ κ₂ L₂ B K e₀ mode)
    (p₀ : Deck (2*n) (64*z) p) (l₀ : Deck (2*n) (64*z) l)
    (u : b*g*κ₁=1) (v : b*c*a*κ₂=1) :
    ∃ M : R → R, (∀ r,0≤r → Mean w₀ (A.speed p) (D.speed l) b c L₁ L₂ r (M r)) ∧
      ∀ r,0≤r → b*a*g*r*M r=b*a*g*(C₀ r 1-1)+
        poly (a*S₀ r 1) (g*vertical b c C₀ Y₀ r)
          (joint b c S₀ Y₀ r) (A.Y p r) (D.Y l r) := by
  let F := A.solver p p₀
  let Q := D.solver l l₀
  let M := Short.val (Short.profile P₀ T₀ V₀ W₀ F.model.X Q.model.X)
  refine ⟨M,fun r hr => solution F Q hc (le_of_lt hb) hl unit path id hr,?_⟩
  intro r hr
  exact readCharges a g b c κ₁ κ₂ (M r) r _ _ _ _ _ _ (A.Y p r) (D.Y l r)
    (readMean hl hb id hr F.model.X Q.model.X) u v (A.report p p₀ r) (D.report l l₀ r)

#print axioms regionRead

end Optical.Taper.Fixed
