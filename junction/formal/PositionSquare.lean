import PositionLayerLow
import PositionLayerHigh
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

theorem squaredFloor (p : Scales k a B q N Z) (l : 4*a≤L)
    (o : Trace (layer Z N B a K k θ) L K r ρ f g)
    (quiet : Quiet Z B k θ r) (hi : 1<B*r*a^2) :
    B*a^2≤9*r*(a*ρ)^2 := by
  obtain ⟨D,j,u,z,s⟩ := p.selectD o.src.complete o.rate
  have cal : B*r*D^2=1 := by
    rcases z with e|e
    · rw [e] at s; exact False.elim (not_lt_of_ge s hi)
    exact e
  have e:=layerLow p l o quiet j u z s
  have t:=square (le_of_lt (mul_pos p.kp j)) e
  have :=mul_le_mul_of_nonneg_left t (mul_nonneg o.rate (sq_nonneg (a:=a)))
  have :=congrArg (fun x:R=>x*(B*a^2)) cal
  grind (ematch := 0)

theorem squaredTop (p : Scales k a B q N Z) (l : 4*a≤L)
    (o : Trace (layer Z N B a K k θ) L K r ρ f g)
    (i₀ : i<k) (t : Brouwer.Box k θ) (y : θ i=1)
    (cal : 4*B*r*N*(Z (i+1))^2=1) :
    N*r*(a*ρ)^2≤25*(B*a^2) ∧ N*(a*ρ)≤3*(B*a^2) := by
  have e:=layerHigh p l o i₀ t y cal
  have s:=square (le_of_lt o.positive) e
  have :=mul_le_mul_of_nonneg_left s
    (mul_nonneg (mul_nonneg (le_of_lt p.np) o.rate) (sq_nonneg (a:=a)))
  have :=congrArg (fun x:R=>x*(B*a^2)) cal
  have z:=mul_le_mul_of_nonneg_left e (le_of_lt (mul_pos p.np p.left))
  have v : 4*N*Z (i+1)≤a := by rw [p.ratio];exact p.bound _
  have :=mul_le_mul_of_nonneg_right v (le_of_lt (mul_pos p.kp p.left))
  have :=mul_pos p.kp (psq p.left)
  grind (ematch := 0)

theorem crossLow (u : 0≤x) (h : 0≤y) (s : 0≤r)
    (p : T≤9*r*x^2) (v : T≤9*r*y^2) : T≤9*r*x*y := by
  by_cases m : x≤y
  · have :=mul_le_mul_of_nonneg_left m (mul_nonneg s u);grind
  have :=mul_le_mul_of_nonneg_left (show y≤x by grind) (mul_nonneg s h);grind

theorem crossHigh (u : 0≤x) (h : 0≤y) (s : 0≤r)
    (p : r*x^2≤25*T) (v : r*y^2≤25*T) : r*x*y≤25*T := by
  by_cases m : x≤y
  · have :=mul_le_mul_of_nonneg_left m (mul_nonneg s h);grind
  have :=mul_le_mul_of_nonneg_left (show y≤x by grind) (mul_nonneg s u);grind

#print axioms squaredTop

end Position
