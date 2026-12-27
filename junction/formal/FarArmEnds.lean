import FarArmBalance
import FarArmShape
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

variable (e₀ : Switch.BM.Exponential E) (p₀ : Balance h (E (-h)) A B)
include e₀ p₀

theorem firstLeft :
    wave E h 1 A B (-E (-h)) (E (-h)*A) (-(E (-h)*B)) 0=0 ∧
    wave E h 2 (2*A+2) (2*B+A) 0 (2*(-E (-h))) (E (-h)*A) 0=0 := by
  have i:=p₀.left
  unfold Qval at i
  have a:=congrArg (fun y=>E (-h)*y) i
  have b:=congrArg (fun y=>E (-h)*y) p₀.right
  unfold wave
  rw [show (2:R)*0+ -2*h= -h+ -h by grind,e₀.add]
  grind (ematch := 0)

theorem firstRight :
    wave E h 1 A B (-E (-h)) (E (-h)*A) (-(E (-h)*B)) h=0 ∧
    wave E h 2 (2*A+2) (2*B+A) 0 (2*(-E (-h))) (E (-h)*A) h=0 := by
  have i:=p₀.left
  unfold Qval at i
  have :=p₀.right
  unfold wave
  rw [show 2*h+ -2*h=0 by grind,e₀.zero]
  grind (ematch := 0)

omit p₀ in
theorem across (e : 2*t=h) (A B : R) :
    wave E h 1 A B (-E (-h)) (E (-h)*A) (-(E (-h)*B)) t=0 := by
  unfold wave
  rw [show 2*t+ -2*h= -h by grind,show t-h= -t by grind]
  grind
#print axioms firstLeft

end FarArm

