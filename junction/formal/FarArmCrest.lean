import FarArmShape
import FarArmFive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem waveRise (e₀ : Switch.BM.Exponential E) (h B C : R) :
    RisingThree (wave E h 8 B C 0 0 0) := by
  have z (x) (i : wave E h 8 B C 0 0 0 x=0) :
      8*x^2+(B-16*h)*x+(8*h^2-B*h+C)=0 := by
    have t:=e₀.pos (2*x+ -2*h)
    unfold wave at i
    apply le_antisymm <;>apply (mul_le_mul_iff_of_pos_left t).mp <;>grind
  intro a b x l k i j
  have m:=upQuad l k (z a i) (z b j)
  have :=mul_pos (e₀.pos (2*x+ -2*h))
    (show 0<8*(x-h)^2+B*(x-h)+C by grind)
  unfold wave
  grind

theorem emerge (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (d : wave E h 1 A B u v w 0=0) (a : wave E h 2 (2*A+2) (2*B+A) 0 (2*u) v 0=0)
    (t₀ : 0<t) (p : t<h) (g : wave E h 1 A B u v w t=0)
    (m : wave E h 1 A B u v w h=0) (n : wave E h 2 (2*A+2) (2*B+A) 0 (2*u) v h=0)
    (l : h<x) : 0<wave E h 1 A B u v w x := by
  have r:=waveStep e₀ h 1 A B u v w
  simp only [Semiring.mul_one] at r
  have s:=waveStep e₀ h 2 (2*A+2) (2*B+A) 0 (2*u) v
  have q:=waveStep e₀ h (2*2) (2*(2*A+2)+2*2) (2*(2*B+A)+(2*A+2)) 0 (2*0) (2*u)
  simp only [show (2:R)*(2*2)=8 by grind,Semiring.mul_zero] at q
  rw [Semiring.mul_zero] at s
  exact five hc r s q (waveRise e₀ _ _ _) d a t₀ p g m n l
#print axioms emerge

end FarArm

