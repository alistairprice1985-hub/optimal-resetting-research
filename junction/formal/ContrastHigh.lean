import JunctionLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}

/-- Positive-rate branch for the compactness proof. -/
def High (hc:CompleteUnit R) : Prop :=
  ∀ δ:R, 0<δ → ∃ L K:R,0<L ∧ 1<K ∧ ∀ {b c x y:R} {w₀ w₁ w₂:R → R}
    (g₀:Arbor.Medium w₀ w₁ w₂ b c x y K) {M₀:R → Jet R},
    CurveData g₀ hc M₀ → (L≤x ∨ L≤y) →
    ∀ r,δ≤r → r≤384 → (M₀ r).d=0 → 0<(M₀ r).dd
end Contrast
