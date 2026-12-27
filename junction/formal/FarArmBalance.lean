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

def Qval (A B s : R) := s^2+A*s+B
def weight (E : R → R) (A B s : R) := E s*Qval A B s
def integral (E : R → R) (A B s : R) := E s*Qval (A-2) (B-A+2) s
def diff (E : R → R) (A B s : R) := E s*(Qval A B s+2*s+A)

structure Balance (h q A B : R) : Prop where
  nn : 0≤h
  a : A≤0
  b : 0≤B
  left : q*Qval A B (-h)=B
  right : 2*B+(1+q)*A=2*h*q
  flat : h=0 → A=0 ∧ B=0

theorem balanced (hp : 0<h) (l : 0<q) (u : q≤1) (v : 1-h≤q)
    (w : 0<1-q^2-2*h*q) : ∃ A B,Balance h q A B := by
  let d:=1-q^2-2*h*q
  have p : 0<d:=w
  let a:=2*h*q*(1-q-h)*d⁻¹
  let b:=q*h^2*(1-q)*d⁻¹
  have i : a*d=2*h*q*(1-q-h):=by
    unfold a;rw [Semiring.mul_assoc (a:=2*h*q*(1-q-h)),Field.inv_mul_cancel (by grind)];grind
  have j : b*d=q*h^2*(1-q):=by
    unfold b;rw [Semiring.mul_assoc (a:=q*h^2*(1-q)),Field.inv_mul_cancel (by grind)];grind
  refine ⟨a,b,le_of_lt hp,?_,?_,?_,?_,fun _=>by grind⟩
  · apply (mul_le_mul_iff_of_pos_right p).mp
    have :=mul_nonneg (le_of_lt (mul_pos hp l)) (show 0≤ -(1-q-h) by grind)
    grind
  · apply (mul_le_mul_iff_of_pos_right p).mp
    have :=mul_nonneg (mul_nonneg (le_of_lt l) (sq_nonneg (a:=h))) (show 0≤1-q by grind)
    grind
  · have :=congrArg (fun x=>q*h*x) i
    have :=congrArg (fun x=>q*x) j
    apply le_antisymm <;>apply (mul_le_mul_iff_of_pos_right p).mp <;>
      unfold Qval <;>unfold d at * <;>grind (ematch := 0)
  have :=congrArg (fun x=>q*x) i
  apply le_antisymm <;>apply (mul_le_mul_iff_of_pos_right p).mp <;>
    unfold d at * <;>grind (ematch := 0)
#print axioms balanced

end FarArm

