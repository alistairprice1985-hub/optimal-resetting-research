import FarArmSandwich
import FarArmEscape
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Stopped
variable {N₀ : Ultra R} {P₀ Q₀ : R→Prop} {p₀ z₀ d₀ e₀' x₀ y₀ : R→R}
variable {Y₀ : R→R→R}

def full (E : R→R) (p x y z : R) :=
  (3*E z-E (p*z))+y*(E z+E (p*z))+x*(E (-z)+E (-(p*z)))+x*y*(3*E (-z)-E (-(p*z)))
def normal (x y : R) := 2*(1+x)*(1+y)

theorem sumLength (e₀ : Switch.BM.Exponential E) (x y z A : R) :
    2*E (-(z*(x+y)))*Clear.C E z (x+y+A)=
      E (A*z)+tail E x z*tail E y z*E (-(A*z)) := by
  unfold Clear.C tail
  have t : (2:R)≠0:=by grind
  rw [show 2*E (-(z*(x+y)))*(2⁻¹*(E (z*(x+y+A))+E (-(z*(x+y+A)))))=
      2*2⁻¹*(E (-(z*(x+y)))*E (z*(x+y+A))+E (-(z*(x+y)))*E (-(z*(x+y+A)))) by grind,
      Field.mul_inv_cancel t,Semiring.one_mul,←e₀.add,←e₀.add,←e₀.add,←e₀.add]
  congr 2 <;> grind

theorem diffLength (e₀ : Switch.BM.Exponential E) (x y z A : R) :
    2*E (-(z*(x+y)))*Clear.C E z (x-y+A)=
      tail E y z*E (A*z)+tail E x z*E (-(A*z)) := by
  unfold Clear.C tail
  have t : (2:R)≠0:=by grind
  rw [show 2*E (-(z*(x+y)))*(2⁻¹*(E (z*(x-y+A))+E (-(z*(x-y+A)))))=
      2*2⁻¹*(E (-(z*(x+y)))*E (z*(x-y+A))+E (-(z*(x+y)))*E (-(z*(x-y+A)))) by grind,
      Field.mul_inv_cancel t,Semiring.one_mul,←e₀.add,←e₀.add,←e₀.add,←e₀.add]
  congr 2 <;> grind

theorem topScale (e₀ : Switch.BM.Exponential E) (x y z p : R) :
    2*E (-(z*(x+y)))*Clear.top E z (x+y) (x-y) p=
      full E p (tail E x z) (tail E y z) z := by
  have :=sumLength e₀ x y z p
  have :=diffLength e₀ x y z p
  have b:=sumLength e₀ x y z 1
  have a:=diffLength e₀ x y z 1
  rw [Semiring.one_mul] at a b
  unfold Clear.top full
  grind (ematch := 0)

theorem botScale (e₀ : Switch.BM.Exponential E) (x y z : R) :
    2*E (-(z*(x+y)))*Clear.bot E z (x+y) (x-y)=normal (tail E x z) (tail E y z) := by
  have b:=sumLength e₀ x y z 0
  have a:=diffLength e₀ x y z 0
  simp only [Semiring.add_zero,Semiring.zero_mul,show -(0:R)=0 by grind,e₀.zero] at a b
  unfold Clear.bot normal
  grind (ematch := 0)

theorem normalized (e₀ : Switch.BM.Exponential E)
    (p₀ : UnitRelation E p d e z y) :
    full E p (tail E d z) (tail E e z) z*(1-y)=normal (tail E d z) (tail E e z) := by
  rw [←topScale e₀,←botScale e₀,Semiring.mul_assoc,p₀.1]
#print axioms normalized

end FarArm

