import TwinTrials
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


namespace Panel
variable (o : Panel P₀ S₀ V₀ W₀) (e₀ : Switch.BM.Exponential E)
include o e₀

theorem high (d : Data E P₀ S₀ V₀ W₀ p f) (u : Admissible p) (l : 18≤v) :
    v*5000000000000000+500000000000000≤v*f (rate v) := by
  have m : 0<v := by grind
  have x := mul_pos u.pos m
  have z := o.lower m (range e₀ (show 0≤5*(p*v) by grind)).1 (range e₀ (le_of_lt x)).1
  rw [d.formula v m]
  apply le_trans _ z
  have := right e₀ u.1 l
  have := divSolve (show (0:R)<10 by grind) 1
  grind

theorem wall (d : Data E P₀ S₀ V₀ W₀ p f) (u : Admissible p) :
    5005000000000000<f (rate 18) := by
  have := o.high e₀ d u (le_refl _);grind

theorem beyond (hc : CompleteUnit R) (d : Data E P₀ S₀ V₀ W₀ p f) (u : Admissible p)
    (l : rate 18≤r) : 5000000000000000<f r := by
  obtain ⟨v,j,t⟩ := rateExists hc (lt_of_lt_of_le (ratePos (by grind)) l)
  rw [←t] at l ⊢
  have z := o.high e₀ d u ((rateOrder (by grind) (le_of_lt j)).mp l)
  apply (mul_lt_mul_iff_of_pos_left j).mp;grind

theorem before (hc : CompleteUnit R) (d : Data E P₀ S₀ V₀ W₀ 1 f)
    (l : 0≤r) (u : r≤rate 18) : 5005000000000000<f r := by
  by_cases j : r=0
  · rw [j];exact o.origin d (by unfold Admissible;grind)
  obtain ⟨v,h,t⟩ := rateExists hc (show 0<r by grind)
  rw [←t] at u ⊢
  have a := left e₀ h ((rateOrder (le_of_lt h) (by grind)).mp u)
  apply (mul_lt_mul_iff_of_pos_left h).mp
  rw [d.formula v h,Semiring.one_mul]
  have z := o.lower h (range e₀ (show 0≤5*v by grind)).1 (range e₀ (le_of_lt h)).1
  apply lt_of_lt_of_le _ z;grind

theorem early (d : Data E P₀ S₀ V₀ W₀ p f) (u : 100*p=17) :
    ∃ r, 0≤r ∧ r≤rate 18 ∧ f r<5000000000000000 := by
  let v : R := 50/17
  have j : 17*v=50 := divSolve (by grind) _
  exact ⟨rate v,rateNonneg _,le_of_lt (rateStrict (by grind) (by grind)),o.low e₀ d u j⟩
end Panel
#print axioms Panel.before
#print axioms Panel.beyond
end Twin
