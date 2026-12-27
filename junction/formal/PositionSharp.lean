import PositionPath
import RippleRoute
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

open Ripple
private theorem sinPrice {σ₀ : Density L w} (p : Pair (kernel hc σ₀) C₀ S₀)
    (flat : ∀ x,Inside L x → w x=1) (l : 0≤r) (m : 4*r≤1) (a : Inside L x) (b₀ : x≤1) :
    0≤S₀ r x ∧ S₀ r x≤(1+2*r)*x := by
  obtain ⟨_⟩ := Bridge.metric hc
  obtain ⟨_,v,_,e,_,B₀,_,V₀⟩ := frame (le_trans a.1 a.2) p l
  have s₀ (t:R) (i:Inside L t) := le_trans i.1 (Optical.Taper.sinDown p l i).1
  have z := Robust.strand e flat s₀ (by grind) l a b₀
  rw [B₀,V₀] at z
  obtain ⟨_,_,_,j,k⟩ := Robust.pair p flat l m a b₀
  have := mul_le_mul_of_nonneg_left k l
  have := mul_le_mul_of_nonneg_right b₀ (mul_nonneg l j)
  have := mul_nonneg l a.1
  exact ⟨j,by grind⟩

theorem sharp (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀) (l : 0≤r) (m : 4*r≤1) :
    (W₀ r).v≤(1+6*r)*(b*c) := by
  have h := p.first
  have s := p.last
  have j := p.unit
  obtain ⟨t,u⟩ := sinPrice p.path.full (fun _ _ => rfl) l m ⟨le_of_lt h,by grind⟩ (by grind)
  obtain ⟨v,w⟩ := sinPrice p.path.suffix (fun _ _ => rfl) l m (endpoint (le_of_lt s)) (by grind)
  rw [(p.match₀.identify _ l).2.2.2]
  have := product t v u w
  have q := mul_le_mul_of_nonneg_right m l
  have := mul_le_mul_of_nonneg_right (show (1+2*r)^2≤1+6*r by grind) (le_of_lt (mul_pos h s))
  grind


#print axioms sharp
end Position
