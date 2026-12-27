import RobustFactors

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

open Robust
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}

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

end Ripple

