import FarArmEnds
import FarArmCrest
import FarArmDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

theorem reflectWave (e₀ : Switch.BM.Exponential E) (h A B w : R) :
    wave E h 1 A B (-E (-h)) (E (-h)*A) (-(E (-h)*B)) (h+w)=
    E w*(weight E A B w-weight E A B (-h-w)) := by
  have y : E w*E (-h-w)=E (-h):=by rw [←e₀.add,show w+(-h-w)= -h by grind]
  have :=congrArg (fun v=>v*Qval A B (-h-w)) y
  unfold wave weight
  rw [show 2*(h+w)+ -2*h=w+w by grind,e₀.add]
  unfold Qval at *
  grind (ematch := 0)

theorem reflected (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Balance h (E (-h)) A B) (i : 0<x) :
    weight E A B (-h-x)<weight E A B x := by
  by_cases z : h=0
  · obtain ⟨a,b⟩:=p₀.flat z
    have :=mul_lt_mul_of_pos_right (e₀.strict (show -h-x<x by grind)) (mul_pos i i)
    unfold weight Qval
    rw [z,a,b]
    rw [z] at this
    grind
  have l : 0<h:=by have :=p₀.nn;grind
  obtain ⟨u,v⟩:=firstLeft e₀ p₀
  obtain ⟨y,g⟩:=firstRight e₀ p₀
  have m : 2*(h/2)=h:=by grind
  have a:=emerge hc e₀ u v (by grind : 0<h/2) (by grind) (across e₀ m A B)
    y g (by grind : h<h+x)
  rw [reflectWave e₀] at a
  apply (mul_lt_mul_iff_of_pos_left (e₀.pos x)).mp
  grind

theorem nonnegative (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (p₀ : Balance h (E (-h)) A B) (x : R) : 0≤weight E A B x := by
  have left (y : R) (i : y≤0) : 0≤weight E A B y := by
    have :=mul_nonneg (show 0≤ -A by have :=p₀.a;grind) (show 0≤ -y by grind)
    have :=sq_nonneg (a:=y)
    have :=p₀.b
    exact mul_nonneg (le_of_lt (e₀.pos _)) (by unfold Qval;grind)
  by_cases y : x≤0
  · exact left _ y
  exact le_trans (left _ (by have :=p₀.nn;grind))
    (le_of_lt (reflected hc e₀ p₀ (by grind : 0<x)))
#print axioms reflected

end FarArm

