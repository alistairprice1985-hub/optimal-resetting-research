import FarArmDifferential
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

def wave (E : R → R) (h A B C u v w x : R) :=
  E (2*x+ -2*h)*(A*(x-h)^2+B*(x-h)+C)+(u*x^2+v*x+w)

theorem waveStep (e₀ : Switch.BM.Exponential E) (h A B C u v w : R) :
    Short.D (wave E h A B C u v w)
      (wave E h (2*A) (2*B+2*A) (2*C+B) 0 (2*u) v) := by
  have f:=shiftBy (R:=R) h
  have g:=((scale (square f) A).add (scale f B)).add (Short.D.const C)
  have k:=((scale (square Short.D.id) u).add (scale Short.D.id v)).add (Short.D.const w)
  exact (((expLinear e₀ 2 (-2*h)).mul g).add k).eq (by intro x _;unfold wave;grind)
#print axioms waveStep

end FarArm

