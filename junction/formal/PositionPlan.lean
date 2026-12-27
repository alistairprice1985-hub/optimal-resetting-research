import PositionScales
import PositionReserve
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

theorem bc : 0<b*c ∧ b*c≤1 := by
  have := p.unit
  have := p.bp; have := p.cp
  exact ⟨mul_pos p.bp p.cp,le_trans (Robust.mul (le_of_lt p.bp) (le_of_lt p.cp)
    (by grind : b≤1) (by grind : c≤1)) (by grind)⟩

theorem positive : 0<T := by
  rw [←p.link₁]
  exact mul_pos (lt_of_lt_of_le zero_lt_one p.bp₁) (psq p.left)

theorem wide : T≤A := by
  have h:=mul (le_of_lt p.left) (le_of_lt p.right) p.tiny
    (le_trans p.slim p.bc.2)
  have :=mul_le_mul_of_nonneg_right h (le_of_lt p.positive)
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
  rw [p.level]
  grind

theorem bank : T*b≤K*a₁*a₂^2 ∨ T*b≤K*a₂*a₁^2 := by
  have cp:=p.cp
  have :=p.level
  rcases p.cover with l|l
  · right
    apply (mul_le_mul_iff_of_pos_left cp).mp
    have := mul_le_mul_of_nonneg_left l (le_of_lt (mul_pos p.left p.right))
    grind (ematch := 0)
  left
  apply (mul_le_mul_iff_of_pos_left cp).mp
  have := mul_le_mul_of_nonneg_left l (le_of_lt (mul_pos p.left p.right))
  grind (ematch := 0)

theorem low (s : Bounds b c r P S V W) (j : 0<ρ) (i : 0<σ) (tr : T*r≤1)
    (l : K*a₁≤5*ρ ∨ 1≤5*r*a₁*ρ)
    (u : K*a₂≤5*σ ∨ 1≤5*r*a₂*σ) :
    A≤25*bill r P S V W ρ σ := by
  have a : T≤K*a₁^2 := p.link₁ ▸ mul_le_mul_of_nonneg_right p.cap₁ (sq_nonneg (a:=a₁))
  have d : T≤K*a₂^2 := p.link₂ ▸ mul_le_mul_of_nonneg_right p.cap₂ (sq_nonneg (a:=a₂))
  have z:=reserveCore s j i p.left p.right p.positive tr a d p.bank l u
  apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
  rw [p.level]
  grind (ematch := 0)

end Plan
#print axioms Plan.low

end Position
