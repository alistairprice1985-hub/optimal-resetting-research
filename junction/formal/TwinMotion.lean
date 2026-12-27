import TwinData
import TwinTan
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
variable {P₀ S₀ V₀ W₀:R → R} {Φ : R → R → R}


theorem billMove (h : 0≤δ) (i₀ : δ≤1) (l : 0≤P) (a : 0≤S) (b₀ : 0≤V)
    (c₀ : 0≤W) (j₀ : 0≤v) (x₀ : 0≤x) (y₀ : 0≤y) (u : 0≤X) (w : 0≤Y)
    (lx : x≤(1+12*δ)*X) (ly : y≤(1+12*δ)*Y) :
    combo v P S V W x y≤(1+168*δ)*combo v P S V W X Y := by
  have r := mul_le_mul_of_nonneg_left i₀ h
  have g := mul_nonneg u w
  have z := mul_le_mul_of_nonneg_right
    (show (1+12*δ)*(1+12*δ)≤1+168*δ by grind) g
  have := mul x₀ y₀ lx ly
  have j : x*y≤(1+168*δ)*(X*Y) := by grind
  have e₁ := mul_le_mul_of_nonneg_left j (mul_nonneg c₀ j₀)
  have e₂ := mul_le_mul_of_nonneg_left lx a
  have e₃ := mul_le_mul_of_nonneg_left ly b₀
  have := mul_nonneg h (mul_nonneg a u)
  have := mul_nonneg h (mul_nonneg b₀ w)
  have := mul_nonneg h (mul_nonneg j₀ l)
  unfold combo;grind

theorem move (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (o : Panel P₀ S₀ V₀ W₀)
    (v₀ : ∀ p:R, Admissible p → Data E P₀ S₀ V₀ W₀ p (Φ p))
    (r:R) (u : 0≤r) : Change (fun p => Φ p r) := by
  intro x y δ j k l m n
  have a := v₀ x j
  have b₀ := v₀ y k
  by_cases h : r=0
  · subst r
    dsimp only
    rw [a.initial,b₀.initial]
    have := mul_nonneg l (o.base _ (le_refl _))
    have := mul_le_mul_of_nonneg_left k.1 l;grind
  obtain ⟨v,p,t⟩ := rateExists hc (show 0<r by grind)
  have f₀ := mul_pos j.pos p
  have g₀ := mul_pos k.pos p
  have d := ratio e₀ l k.1 j.pos n (le_of_lt p)
  have e₁ := ratio e₀ l k.1 j.pos n (show 0≤5*v by grind)
  rw [show x*(5*v)=5*(x*v) by grind,show y*(5*v)=5*(y*v) by grind] at e₁
  obtain ⟨s,t₁,t₂⟩ := o.side _ p
  have z := billMove l m (o.base _ (le_of_lt p)) (le_trans zero_le_one s)
    (le_trans zero_le_one t₁) (le_trans zero_le_one t₂) (le_of_lt p)
    (range e₀ (show 0≤5*(x*v) by grind)).1 (range e₀ (le_of_lt f₀)).1
    (range e₀ (show 0≤5*(y*v) by grind)).1 (range e₀ (le_of_lt g₀)).1 e₁ d
  rw [←a.formula v p,←b₀.formula v p,t] at z
  apply (mul_le_mul_iff_of_pos_left p).mp;grind
#print axioms move
end Twin
