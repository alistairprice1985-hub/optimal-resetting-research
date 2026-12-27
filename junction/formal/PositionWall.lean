import PositionPlan
import PositionSquare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace Position
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

variable {w' g' : R → R} {Z' : Nat → R} {N ϕ ϑ ξ ζ ι κ L₁ L₂ B₁ B₂ a₁ a₂ τ : R}

namespace Plan
variable (p : Plan b c L₁ L₂ K T a₁ a₂ B₁ B₂ A)
include p

variable (v₁ : Scales k a₁ B₁ Q N Z) (v₂ : Scales k a₂ B₂ Q N Z')
include v₁ v₂

theorem wall
    (s : Bounds b c r P S V W)
    (o : Trace (layer Z N B₁ a₁ K k θ) L₁ K r ρ f g)
    (z : Trace (layer Z' N B₂ a₂ K k θ) L₂ K r σ w' g')
    (quiet : Quiet Z B₁ k θ r) : A≤25*bill r P S V W ρ σ := by
  by_cases t : T*r≤1
  · exact p.low s o.positive z.positive t (layerReserve v₁ p.less o) (layerReserve v₂ p.more z)
  have m := sameQuiet v₁ v₂ (p.link₁.trans p.link₂.symm) quiet
  have u : 1<B₁*r*a₁^2 := by
    have := congrArg (fun e:R=>e*r) p.link₁;grind
  have v : 1<B₂*r*a₂^2 := by
    have := congrArg (fun e:R=>e*r) p.link₂;grind
  have l:=squaredFloor v₁ p.less o quiet u
  have j:=squaredFloor v₂ p.more z m v
  rw [p.link₁] at l
  rw [p.link₂] at j
  have h:=crossLow (le_of_lt (mul_pos p.left o.positive)) (le_of_lt (mul_pos p.right z.positive))
    s.rate l j
  have :=mul_le_mul_of_nonneg_left h (le_of_lt p.bc.1)
  have a:=(lowerBill s (le_of_lt o.positive) (le_of_lt z.positive)).2.2
  have :=mul_le_mul_of_nonneg_right a (le_of_lt (mul_pos p.left p.right))
  have :=mul_pos p.bc.1 p.positive
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
  rw [p.level]
  grind (ematch := 0)

end Plan
#print axioms Plan.wall

end Position
