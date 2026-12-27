import FarArmOperator
import FarArmGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

def numerator (E : R→R) (p ε μ a z : R) :=
  3*E z-E (p*z)-2+a*(E ((ε-μ)*z)+E ((ε*p-μ)*z)-2*E (-μ*z))
def base (E : R→R) (μ a z : R) := 2*(1+a*E (-μ*z))
def denominator (E : R→R) (μ a z : R) := z^2*base E μ a z

theorem numeratorRule (e₀ : Switch.BM.Exponential E) (Z A B p ε μ a : R) :
    Test Z A B (numerator E p ε μ a)
      (3*integral E A B Z-integral E A B (p*Z)-2*integral E A B 0+
        a*(integral E A B (ε*Z-μ*Z)+integral E A B (ε*p*Z-μ*Z)-2*integral E A B (-(μ*Z)))) := by
  let d:=term e₀ Z A B
  have t:=((((d 1).scale 3).minus (d p)).minus ((d 0).scale 2)).plus
    ((((d (ε-μ)).plus (d (ε*p-μ))).minus ((d (-μ)).scale 2)).scale a)
  simp only [Semiring.one_mul,Semiring.zero_mul,e₀.zero,Semiring.mul_one] at t
  rw [show (ε-μ)*Z=ε*Z-μ*Z by grind,show (ε*p-μ)*Z=ε*p*Z-μ*Z by grind,
    show -μ*Z= -(μ*Z) by grind] at t
  exact t

theorem denominatorRule (e₀ : Switch.BM.Exponential E) (Z A B μ a : R) :
    Test Z A B (denominator E μ a)
      (2*(Z^2*diff E A B 0+a*(Z^2*diff E A B (-(μ*Z))))) := by
  have t:=((padded e₀ Z A B 0).plus ((padded e₀ Z A B (-μ)).scale a)).scale 2
  simp only [Semiring.zero_mul,e₀.zero,Semiring.mul_one] at t
  rw [show -μ*Z= -(μ*Z) by grind] at t
  rw [show denominator E μ a=(fun x=>2*(x^2+a*(x^2*E (-μ*x)))) by
    funext x;unfold denominator base;grind]
  exact t
#print axioms numeratorRule
#print axioms denominatorRule

end FarArm

