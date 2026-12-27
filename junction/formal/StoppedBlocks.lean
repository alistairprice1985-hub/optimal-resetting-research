import StoppedMesh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}
variable {W N H : Nat → R} {A : R}

def duration (h : R) (i j : Nat) := (j:R)*h-(i:R)*h

structure Control (W N H : Nat → R) (h e C B A : R) : Prop where
  step : 0<h
  coeff : 0≤C
  tail : 0≤B
  price : 0≤A
  dec : ∀ i j,i≤j → H j≤H i
  osc : ∀ i j,i≤j →
    let z:=e+C*duration h i j+B*(H i-H j)
    N i-z≤N j ∧ N j≤N i+z
  rate : ∀ k,h*(N (k+1)-A*h)≤W (k+1)-W k ∧ W (k+1)-W k≤h*(N (k+1)+A*h)

theorem Control.point (q : Control W N H h e C B A) (l : i≤k) (u : k<j) :
    let z:=e+C*duration h i j+B*(H i-H j)+A*h
    h*(N i-z)≤W (k+1)-W k ∧ W (k+1)-W k≤h*(N i+z) := by
  have a:=q.osc i (k+1) (by omega)
  have b:=mul_le_mul_of_nonneg_left (q.dec (k+1) j u) q.tail
  have d:=mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le (R:=R) _ _ u) (le_of_lt q.step)) q.coeff
  have v:=q.rate k
  let z:=e+C*duration h i j+B*(H i-H j)+A*h
  have x : N i-z≤N (k+1)-A*h ∧ N (k+1)+A*h≤N i+z := by
    unfold z duration
    unfold duration at a
    grind (ematch := 0)
  exact ⟨le_trans (mul_le_mul_of_nonneg_left x.1 (le_of_lt q.step)) v.1,
    le_trans v.2 (mul_le_mul_of_nonneg_left x.2 (le_of_lt q.step))⟩

theorem Control.block (q : Control W N H h e C B A) (l : i≤j) :
    let z:=e+C*duration h i j+B*(H i-H j)+A*h
    duration h i j*(N i-z)≤W j-W i ∧ W j-W i≤duration h i j*(N i+z) := by
  let z:=e+C*duration h i j+B*(H i-H j)+A*h
  have r (k : Nat) (x : i≤k) (y : k≤j) :
      duration h i k*(N i-z)≤W k-W i ∧ W k-W i≤duration h i k*(N i+z) := by
    induction k with
    | zero =>
      rw [show i=0 by omega];unfold duration;grind
    | succ k ih =>
      by_cases t : i=k+1
      · rw [t];unfold duration;grind
      have a:=ih (by omega) (by omega)
      have b:=q.point (i:=i) (j:=j) (k:=k) (by omega) y
      rw [show duration h i (k+1)=duration h i k+h by unfold duration;rw [Semiring.natCast_succ];grind]
      unfold z at a ⊢
      grind (ematch := 0)
  exact r j l (Nat.le_refl _)
#print axioms Control.block

end Stopped
