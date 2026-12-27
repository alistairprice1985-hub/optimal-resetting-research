import FarArmQuotient
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

structure Shape (p ε μ a : R) : Prop where
  range : -1≤p ∧ p≤1
  sign : ε=1 ∨ ε= -1
  length : 0≤μ
  mode : a=1 ∨ (a=0 ∧ μ=0)

theorem rules (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Shape p ε μ a) (i : 0<Z) :
    ∃ A B x,0<x ∧ Test Z A B (numerator E p ε μ a) x ∧ Test Z A B (denominator E μ a) 0 := by
  obtain ⟨A,B,t⟩:=choose hc e₀ (mul_nonneg p₀.length (le_of_lt i))
  have x:=numeratorRule e₀ Z A B p ε μ a
  have y:=denominatorRule e₀ Z A B μ a
  have m:=signs hc e₀ t i p₀.range
  have u:=cancels e₀ t
  refine ⟨A,B,_,?_,x,?_⟩
  · rcases p₀.mode with k|⟨k,_⟩
    · have l:=mul_le_mul_of_nonneg_right p₀.range.1 (le_of_lt i)
      have v:=mul_le_mul_of_nonneg_right p₀.range.2 (le_of_lt i)
      have g : -Z≤ε*Z ∧ -Z≤ε*p*Z:=by
        rcases p₀.sign with a|a <;>rw [a] <;>grind
      rw [k,Semiring.one_mul]
      exact m.2 _ _ g.1 g.2
    rw [k,Semiring.zero_mul,Semiring.add_zero];exact m.1
  have z : 2*(Z^2*diff E A B 0+a*(Z^2*diff E A B (-(μ*Z))))=0:=by
    rcases p₀.mode with k|⟨k,l⟩
    · rw [k,show diff E A B (-(μ*Z))= -(diff E A B 0) by grind];grind
    rw [show -(μ*Z)=0 by rw [l];grind] at u
    rw [k,show diff E A B 0=0 by grind];grind
  rw [z] at y
  exact y
#print axioms rules

end FarArm

