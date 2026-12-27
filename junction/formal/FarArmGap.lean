import FarArmReflection
import FarArmPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem gap (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Balance h (E (-h)) A B) (i : 0<Z) :
    integral E A B (-h)-integral E A B (-h-Z)<
      integral E A B Z-integral E A B 0 := by
  have a:=(leftPr e₀ 0 A B).add (rightPr e₀ h A B)
  have j:=a.strict hc (le_refl _) i (by
    intro x l _
    have :=reflected hc e₀ p₀ l
    rw [show x+0=x by grind];grind)
  rw [show Z+0=Z by grind,show (0:R)+0=0 by grind,show -h-0= -h by grind] at j
  grind

theorem signs (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Balance h (E (-h)) A B) (i : 0<Z) (l : -1≤p ∧ p≤1) :
    0<3*integral E A B Z-integral E A B (p*Z)-2*integral E A B 0 ∧
    ∀ a b:R, -Z≤a → -Z≤b →
      0<3*integral E A B Z-integral E A B (p*Z)-2*integral E A B 0+
        (integral E A B (a-h)+integral E A B (b-h)-2*integral E A B (-h)) := by
  have n:=nonnegative hc e₀ p₀
  have k:=gap hc e₀ p₀ i
  have :=monoPr hc e₀ n (show -h-Z≤ -h by grind)
  have :=monoPr hc e₀ n (show p*Z≤Z by
    have :=mul_le_mul_of_nonneg_right l.2 (le_of_lt i);grind)
  refine ⟨by grind,?_⟩
  intro a b x y
  have :=monoPr hc e₀ n (show -h-Z≤a-h by grind)
  have :=monoPr hc e₀ n (show -h-Z≤b-h by grind)
  grind

theorem cancels (e₀ : Switch.BM.Exponential E)
    (p₀ : Balance h (E (-h)) A B) :
    diff E A B 0 + diff E A B (-h)=0 := by
  have :=p₀.left
  have :=p₀.right
  unfold diff
  rw [e₀.zero]
  unfold Qval at *
  grind
#print axioms signs

end FarArm

