import FarArmSqueeze
import FarArmSelect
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
def jump (z y t v : R) := z^2*(1-y)*v-y*t^2*(1-v)

theorem passing (j : Lim N₀ z₀ z) (u : Lim N₀ (fun h=>Y₀ h ((z₀ h)^2)) y)
    (w : Lim N₀ (fun h=>Y₀ h (t^2)) v)
    (l : N₀.ev (fun h=>estimate (Y₀ h) ((z₀ h)^2) δ)) (k : δ≤t^2) :
    jump z y t v ≤ t^2*cost δ*(t^2-z^2)^3 ∨ jump z y t v ≤ t^2*cost δ*(z^2-t^2)^3 := by
  have a:=sq j
  have b:=Lim.const N₀ 1
  have c:=Lim.const N₀ (t^2)
  have d:=Lim.const N₀ (t^2*cost δ)
  have lhs:=((a.mul (b.sub u)).mul w).sub ((u.mul c).mul (b.sub w))
  have v₀:=expand l (Q:=fun h=>gapValue (Y₀ h) ((z₀ h)^2) (t^2)≤
      t^2*cost δ*(t^2-(z₀ h)^2)^3 ∨ gapValue (Y₀ h) ((z₀ h)^2) (t^2)≤
      t^2*cost δ*((z₀ h)^2-t^2)^3) (fun _ q=>q _ k)
  rcases split v₀ with g|g
  · exact .inl (lhs.le (d.mul (cube (c.sub a))) g)
  exact .inr (lhs.le (d.mul (cube (a.sub c))) g)

def form (E : R→R) (p ε μ a z y t : R) :=
  z^2*(1-y)*numerator E p ε μ a t-y*denominator E μ a t

theorem expandForm (o : Trace E p ε μ a t v) (z y : R) :
    form E p ε μ a z y t = total E p ε μ a t * jump z y t v := by
  have h:=o.eq
  have hv : numerator E p ε μ a t = total E p ε μ a t * v:=by
    unfold total at *;grind (ematch := 0)
  unfold form denominator jump
  rw [hv,←h]
  grind (ematch := 0)

theorem atCenter (o : Trace E p ε μ a z y) : form E p ε μ a z y z=0 := by
  rw [expandForm o,show jump z y z y=0 by unfold jump;grind,Semiring.mul_zero]
#print axioms passing
#print axioms atCenter
end FarArm

