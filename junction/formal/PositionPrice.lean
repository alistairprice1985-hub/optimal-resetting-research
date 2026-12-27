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

theorem upperBill (s : Bounds b c r P S V W) (rp : 0<r) (sm : 4*r≤1) (j : 0<ρ) (i : 0<σ) :
    bill r P S V W ρ σ≤2+2*ρ+2*σ+2*b*c*r*ρ*σ := by
  obtain ⟨u,h,t,v⟩:=s.low rp sm
  have :=mul_le_mul_of_nonneg_right h (le_of_lt j)
  have :=mul_le_mul_of_nonneg_right t (le_of_lt i)
  have :=mul_le_mul_of_nonneg_right v (le_of_lt (mul_pos (mul_pos rp j) i))
  unfold bill
  grind (ematch := 0)

namespace Plan
variable (p : Plan b c L₁ L₂ K T a₁ a₂ B₁ B₂ A)
include p

theorem paid (s : Bounds b c r P S V W) (rp : 0<r) (sm : 4*r≤1) (j : 0<ρ) (i : 0<σ)
    (np : 0<N) (na : N≤T)
    (l : N*r*(a₁*ρ)^2≤25*T ∧ N*(a₁*ρ)≤3*T)
    (h : N*r*(a₂*σ)^2≤25*T ∧ N*(a₂*σ)≤3*T) :
    N*bill r P S V W ρ σ ≤ 64*A := by
  have x :=mul_pos p.left j
  have y :=mul_pos p.right i
  have m:=crossHigh (le_of_lt x) (le_of_lt y) (le_of_lt (mul_pos np rp)) l.1 h.1
  have a : N*ρ≤3*A := by
    have :=mul_le_mul_of_nonneg_left l.2 (le_of_lt p.bc.1)
    have :=mul_le_mul_of_nonneg_right p.slim (le_of_lt (mul_pos np x))
    apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
    have :=p.level
    grind (ematch := 0)
  have d : N*σ≤3*A := by
    have :=mul_le_mul_of_nonneg_left h.2 (le_of_lt p.bc.1)
    have :=mul_le_mul_of_nonneg_right p.tiny (le_of_lt (mul_pos np y))
    apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
    have :=p.level
    grind (ematch := 0)
  have t : N*b*c*r*ρ*σ≤25*A := by
    have :=mul_le_mul_of_nonneg_left m (le_of_lt p.bc.1)
    apply (mul_le_mul_iff_of_pos_left (mul_pos p.left p.right)).mp
    have :=p.level
    grind (ematch := 0)
  have :=mul_le_mul_of_nonneg_left (upperBill s rp sm j i) (le_of_lt np)
  have :=p.wide
  grind (ematch := 0)

end Plan
#print axioms Plan.paid

end Position
