import TaperGrow
import RobustScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}

open Optical.Taper

theorem strand (h : Edge w L r 0 f g)
    (flat : ∀ x, Inside L x → w x=1)
    (fn : ∀ x, Inside L x → 0≤f x) (gn : 0≤g 0) (l : 0≤r)
    (a : Inside L x) (b₀ : x≤1) :
    f x≤f 0+x*g 0+x*r*f x := by
  obtain ⟨s,d,k⟩ := h.second
  have hc := h.complete
  have step (v y:R) (i : 0≤v) (j : v≤y) (u : y≤L) : g v≤g y :=
    rise hc d i j u (by
      intro t r₀ r₁
      have z : Inside L t := ⟨by grind,by grind⟩
      rw [k t z,flat t z]; have := mul_nonneg l (fn t z); grind)
  have pos (y:R) (i : 0≤y) (j : y≤L) : 0≤g y := le_trans gn (step _ _ (le_refl _) i j)
  have b₁ := d.increment hc (le_refl 0) a.1 a.2 (x:=0) (y:=r*f x)
    (by
      intro t i j
      have z : Inside L t := ⟨i,le_trans j a.2⟩
      have u := rise hc h.first i j a.2 (fun _ m n => pos _ (le_trans i m) (le_trans n a.2))
      rw [k t z,flat t z]
      have := mul_nonneg l (fn t z)
      have := mul_le_mul_of_nonneg_left u l; grind)
  have v := mul_le_mul_of_nonneg_right b₀ (mul_nonneg l (fn x a))
  have b₂ := h.first.increment hc (le_refl 0) a.1 a.2 (x:=0) (y:=g x)
    (fun _ i j => ⟨pos _ i (le_trans j a.2),step _ _ i j a.2⟩)
  have := mul_le_mul_of_nonneg_left (show g x≤g 0+r*f x by grind) a.1
  grind

variable {hc : CompleteUnit R} {σ₀ : Density L w} {C₀ S₀ : R → R → R}

theorem pair (p : Pair (kernel hc σ₀) C₀ S₀)
    (flat : ∀ x, Inside L x → w x=1)
    (l : 0≤r) (m : 4*r≤1) (a : Inside L x) (b₀ : x≤1) :
    0≤C₀ r x ∧ 3*C₀ r x≤4 ∧ C₀ r x≤1+r*C₀ r x ∧
    0≤S₀ r x ∧ 3*S₀ r x≤4*x := by
  obtain ⟨_⟩ := Bridge.metric hc
  obtain ⟨u,v,d,e,A₀,B₀,U₀,V₀⟩ := frame (le_trans a.1 a.2) p l
  have c₀ (t:R) (i:Inside L t) := le_trans zero_le_one (cosDown p l i)
  have s₀ (t:R) (i:Inside L t) := le_trans i.1 (sinDown p l i).1
  have y := strand d flat c₀ (by grind) l a b₀
  have z := strand e flat s₀ (by grind) l a b₀
  rw [A₀,U₀] at y
  rw [B₀,V₀] at z
  have j (f : R) (h : 0≤f) : x*r*f≤r*f ∧ 4*(r*f)≤f := by
    have := mul_le_mul_of_nonneg_right m h
    have := mul_le_mul_of_nonneg_right b₀ (mul_nonneg l h);grind
  have := j _ (c₀ _ a);have := j _ (s₀ _ a)
  exact ⟨c₀ _ a,by grind,by grind,s₀ _ a,by grind⟩

theorem duo (a : 0≤x) (b₀ : 0≤y) (l : 3*x≤4*A) (u : 3*y≤4*B) : x*y≤2*A*B := by
  have := mul (show 0≤3*x by grind) (show 0≤3*y by grind) l u
  have := mul_nonneg a b₀;grind
#print axioms pair
end Robust
