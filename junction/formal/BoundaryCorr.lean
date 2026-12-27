import TaperCorr
import BoundaryLower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Boundary
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

variable {ε : R}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε }
theorem continuousAdjust (_hc : CompleteUnit R) (en : B*t*d^2=1) (i : 0<B)
    (h : ∀ y : R, patch y → band d n y)
    (F₁ : Shell G₀ 1 X B K a mode) (A₂ : R → R)
    (C S Y : R → R → R) (b c : R) :
    Pointwise (2*n) (Deck (2*n) (64*z)) patch (adjust b c d t n C S Y F₁.Y A₂) := by
  intro y v
  have s := insideAxis G₀.setup.dp (h y v)
  have a := F₁.scalar (le_of_lt (s.positive en i))
  exact continuousError a _ _ _ _ _ _

#print axioms continuousAdjust

end Optical.Taper.Boundary
