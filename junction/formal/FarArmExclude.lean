import FarArmPositive
import FarArmCubic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem forbids (hc : CompleteUnit R) (p₀ : Touch f Z d C)
    (i : 0<Z) (v : Test Z A B f x) : x≤0 := by
  obtain ⟨u,v,m,n,l⟩:= v
  rw [p₀.critical i m,p₀.value] at l
  have :=mul_le_mul_of_nonneg_left (p₀.down hc i m n) (sq_nonneg (a:=Z))
  grind

theorem exclude (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Shape p ε μ a) (i : 0<Z) (l : 0<x) (y : R)
    (t : Touch (fun z=>x*numerator E p ε μ a z-y*denominator E μ a z) Z d C) :
    False := by
  obtain ⟨A,B,g,j,u,v⟩:=rules hc e₀ p₀ i
  have :=forbids hc t i ((u.scale x).minus (v.scale y))
  have :=mul_pos l j
  grind
#print axioms exclude

end FarArm

