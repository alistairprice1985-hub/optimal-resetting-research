import FineProject
import FineMargins
import TaperTotal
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

variable {mode : Boundary.Design R}
open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}

variable {U : (Nat → R) → Nat → R} {V₁ : (Nat → R) → R → R}

theorem familyScalar 
    (F₁ : Boundary.Shell G₀ 1 X B K b mode)
    (coord : ∀ i,i<2*n → Scalar k (Box k) (fun θ => U θ i))
    (q₁ : ∀ θ,Box k θ → Deck (2*n) (64*(t*α)) (U θ))
    (z : ∀ θ,Box k θ → Measured b c B C₀ S₀ Y₀ (F₁.Y (U θ)) A₂ (V₁ θ))
    (hr : 0<r) : Scalar k (Box k) (fun θ => costDifference b B (V₁ θ) r) := by
  have l:=F₁.scalar (le_of_lt hr)
  have j:=via l coord q₁
  have p : Scalar k (Box k) (fun θ => Taper.poly (S₀ r 1)
      (vertical b c C₀ Y₀ r) (joint b c S₀ Y₀ r) (F₁.Y (U θ) r) (A₂ r)) :=
    (((Scalar.const _).mul j).add (Scalar.const _)).add
      (((Scalar.const _).mul j).mul (Scalar.const _))
  apply same (((Scalar.const (b*(C₀ r 1-1))).add p).sub (Scalar.const (B*r)))
  intro θ hθ
  have h:=(z θ hθ).clock r (le_of_lt hr)
  unfold costDifference
  grind (ematch := 0)
#print axioms familyScalar

end Fine

end Optical.Taper
