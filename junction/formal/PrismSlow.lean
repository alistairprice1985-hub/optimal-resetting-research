import PrismPocket
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

open Witness

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

/-- A slow mode on either selected reflecting segment suffices. No
    restriction on the other length or spectral gap is imposed. -/
theorem Physical.slow (hc : CompleteUnit R) (hk : 1≤K)
    (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r) (hz : 1≤Z)
    (ha : 200000≤A) (hd : 1+(k:R)≤D) (cut : 1024000*s=1)
    (mode : (Allowed d K k ∧ Mode d (K⁻¹*s) w₁) ∨ (Allowed e K k ∧ Mode e (K⁻¹*s) w₂))
    (n : Nat) : Bridge.Long m n K Z A D := by
  have v := Moments.cast_nn (R:=R) k
  have g : 1≤D := by grind
  have f : ((k+13:Nat):R)≤A*D := by
    have := mul_le_mul_of_nonneg_right ha (show 0≤D by grind)
    rw [Semiring.natCast_add]; grind
  obtain ⟨y,p,t⟩ := positiveRoot hc (show (0:R)<32*s by grind)
  have u := mul_le_mul_of_nonneg_left (show s≤y^2 by grind) (le_of_lt (inverseScale hk).1)
  rcases mode with ⟨l,m⟩|⟨l,m⟩
  · exact p₀.main hc hk hr w j eq hz (by grind) g l f p (by grind) (m.up u) n
  by_cases b : 1≤2^tinyOrder (order (k+13) 16004)*c
  · exact p₀.bridge hc hk hr w j eq hz (by grind) g l (firstCost ha hd) b p (by grind) (m.up u) n
  obtain ⟨a,i,h⟩ := positiveRoot hc (show 0<s by grind)
  rw [←h] at m cut
  exact p₀.pocket hc hk hr w j eq hz (by grind) g l f i cut m (by grind) n

#print axioms Physical.slow

end Prism
