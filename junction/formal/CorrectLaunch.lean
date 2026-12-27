import CorrectBuild
import CorrectPositive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol
namespace Stripe
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
variable {e V L i j K C : R}
theorem widths (ep : 0<e) (kp : 1<K) (ip : 0<i) (ij : i<j) (cp : 0<C)
    (lo : C*L<1-e^2*j) (hi : 1<C*(L+(K-1)*(L-V*e))) :
    ∃ a d, 0<a ∧ 0<d ∧ ∀ y, Inside 1 y →
      i≤j-(j-i)*y ∧ j-(j-i)*y≤j ∧ 0<a+d*y ∧ V*e+(a+d*y)≤L ∧
      C*(L+(K-1)*(a+d*y))=1-e^2*(j-(j-i)*y) := by
  have p := mul_pos cp (show 0<K-1 by grind)
  obtain ⟨a,u⟩ := divide p (1-e^2*j-C*L)
  obtain ⟨d,v⟩ := divide p (e^2*(j-i))
  have ap : 0<a := (mul_lt_mul_iff_of_pos_left p).mp (by grind)
  have dp : 0<d := (mul_lt_mul_iff_of_pos_left p).mp (by
    have := mul_pos (mul_pos ep ep) (show 0<j-i by grind)
    grind)
  have cap : a+d≤L-V*e := YLow.cancel p (by have := mul_pos (mul_pos ep ep) ip;grind)
  refine ⟨a,d,ap,dp,?_⟩
  intro y h
  have := mul_nonneg (show 0≤j-i by grind) h.1
  have := mul_le_mul_of_nonneg_left h.2 (show 0≤j-i by grind)
  have := mul_nonneg (le_of_lt dp) h.1
  have := mul_le_mul_of_nonneg_left h.2 (le_of_lt dp)
  have m := congrArg (fun x => x*y) v
  dsimp only at m
  grind

theorem launch (t : Tip R) (f : PathParts b c k P S Y U W A)
    (kp : 1<t.K) (vp : 0<V) (ip : 0<i) (ij : i<j)
    (lo : V*t.e*Raw.coeff b c k t.m*L<1-t.e^2*j)
    (hi : 1<V*t.e*Raw.coeff b c k t.m*(L+(t.K-1)*(L-V*t.e))) :
    ∃ (w : R → Stripe t) (D : R), Motion w D ∧
      ∀ y, Inside 1 y → (w y).L=L ∧ (w y).v=V ∧ i≤j-(j-i)*y ∧ j-(j-i)*y≤j ∧
        (w y).cost b c P S Y U 0= -(j-(j-i)*y) := by
  classical
  have cp : 0<Raw.coeff b c k t.m := mul_pos (Raw.loadPos f t.m) f.kp
  obtain ⟨a,d,ap,dp,h⟩ := widths t.ep kp ip ij (mul_pos (mul_pos vp t.ep) cp) lo hi
  let x := fun y : R => if Inside 1 y then y else 0
  have m (y : R) : Inside 1 (x y) := by unfold x; split;assumption;exact ⟨le_refl _,zero_le_one⟩
  have e (y : R) := existsStripe t (le_of_lt kp) vp (h _ (m y)).2.2.1 (h _ (m y)).2.2.2.1
  let w := fun y => Classical.choose (e y)
  have q (y : R) (l : Inside 1 y) : (w y).v=V ∧ (w y).t=a+d*y ∧ (w y).L=L := by
    have u : (w y).v=V ∧ (w y).t=a+d*x y ∧ (w y).L=L := Classical.choose_spec (e y)
    unfold x at u;rw [if_pos l] at u;exact u
  refine ⟨w,d,⟨dp,kp,fun y z l r => (q y l).2.2.trans (q z r).2.2.symm,?_⟩,?_⟩
  · intro y z l r yz
    have := mul_nonneg (le_of_lt dp) (show 0≤z-y by grind)
    rw [(q y l).1,(q z r).1,(q y l).2.1,(q z r).2.1]
    grind
  intro y l
  refine ⟨(q y l).2.2,(q y l).1,(h y l).1,(h y l).2.1,?_⟩
  obtain ⟨o,_⟩ := Cell.longForm (w y).n (le_of_lt (mul_pos (w y).vp t.ep))
    (le_of_lt (w y).tp) (w y).fits
  have z := (w y).initial f
  rw [o,(q y l).1,(q y l).2.1,(q y l).2.2,(h y l).2.2.2.2] at z
  have p : 0<t.e^2 := by have := mul_pos t.ep t.ep;grind
  exact le_antisymm (YLow.cancel p (by grind)) (YLow.cancel p (by grind))
#print axioms launch
end Stripe
end Tip
end Correct
