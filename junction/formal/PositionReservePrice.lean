import PositionReserve
import PositionSharp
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

theorem reservePrice (p : Bounds b c r P S V W) (j : 0<ρ) (i : 0<σ)
    (la : 0<a₁) (lb : 0<a₂) (tp : 0<T) (tr : 64*T*r≤1)
    (a : 10^6*T≤K*a₁^2) (d : 10^6*T≤K*a₂^2)
    (cost : 10^6*T*b≤K*a₁*a₂^2 ∨ 10^6*T*b≤K*a₂*a₁^2)
    (l : K*a₁≤5*ρ ∨ 1≤5*r*a₁*ρ)
    (u : K*a₂≤5*σ ∨ 1≤5*r*a₂*σ) :
    2*T*b*c≤bill r P S V W ρ σ*a₁*a₂ := by
  have h:=mul_pos tp p.left
  have v:=mul_pos h p.last
  have := reserveCore p j i la lb (by grind) tr
    (by grind : 64*T≤K*a₁^2) (by grind : 64*T≤K*a₂^2) (by grind) l u
  grind (ematch := 0)

#print axioms reservePrice

end Position
