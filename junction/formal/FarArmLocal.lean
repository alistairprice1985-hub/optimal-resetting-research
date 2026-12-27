import FarArmTransfer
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
theorem boundTotal (e₀ : Switch.BM.Exponential E) (s : Shape p ε μ a)
    (j : 0<t) (k : t≤2*z) : total E p ε μ a t ≤ 5*E (2*z) := by
  have l:=s.range
  have u:=s.length
  have i:=le_of_lt j
  have l₁:=e₀.mono (le_trans (mul_le_mul_of_nonneg_right
    (show ε-μ≤1 by have :=s.sign;grind) i) (show 1*t≤2*z by grind))
  have l₂:=e₀.mono (le_trans (mul_le_mul_of_nonneg_right
    (show ε*p-μ≤1 by rcases s.sign with f|f <;>rw [f] <;>grind) i) (show 1*t≤2*z by grind))
  have :=e₀.mono k
  have :=e₀.pos (p*t)
  have :=e₀.pos (2*z)
  unfold total numerator base
  rcases s.mode with f|⟨f,_⟩ <;>rw [f] <;>grind (ematch := 0)

theorem near (l : δ≤z^2) (k : 0<h) (s : h<z/4)
    (e : t=z+h ∨ t=z-h) :
    0<t ∧ t≤2*z ∧ δ/2≤t^2 ∧ t^2≤4*z^2 ∧ t^2-z^2≤3*z*h ∧ z^2-t^2≤3*z*h := by
  have i : 0<z:=by grind
  have j:=mul_nonneg (show 0≤z-4*h by grind) (le_of_lt i)
  have q:=mul_nonneg (show 0≤z-4*h by grind) (le_of_lt k)
  have :=mul_pos i k
  have :=sq_nonneg (a:=h)
  have :=sq_nonneg (a:=z)
  rcases e with f|f <;> rw [f] <;>grind (ematch := 0)

theorem cubicMonotone (k : x≤y) : x^3≤y^3 := by
  have b:=sq_nonneg (a:=x)
  have c:=sq_nonneg (a:=y)
  have d:=sq_nonneg (a:=x+y)
  have :=mul_nonneg (show 0≤y-x by grind) (show 0≤x^2+x*y+y^2 by grind)
  grind

def cap (E : R→R) (z δ : R) := 5*E (2*z)*(4*z^2)*cost (δ/2)*(3*z)^3

theorem capPos (e₀ : Switch.BM.Exponential E) (i : 0<z) (d : 0<δ) :
    0≤cap E z δ := by
  have :=e₀.pos (2*z)
  have :=sq_nonneg (a:=z)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by grind) (by grind)) (costPos (by grind)))
    (le_of_lt (power_pos (by grind) 3))
#print axioms boundTotal
#print axioms near
end FarArm

