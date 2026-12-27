import CorrectCrossing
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
variable (t : Tip R) {a b L v z : R}
theorem existsStripe (kp : 1≤t.K) (vp : 0<v) (tp : 0<z) (fit : v*t.e+z≤L) :
    ∃ w : Stripe t, w.v=v ∧ w.t=z ∧ w.L=L := by
  have ep := mul_pos vp t.ep
  have l : 0<L := by grind
  let s := layerSegment t.seg.complete l (show v*t.e≤v*t.e+z by grind) kp (le_refl _)
  obtain ⟨n⟩ := solverExists s
  obtain ⟨d,e⟩ := divide (mul_pos vp tp) (t.e^3)
  exact ⟨⟨L,v,z,d,vp,tp,fit,by grind,s,n⟩,rfl,rfl,rfl⟩

theorem build (kp : 1<t.K) (ap : 0<a) (ab : a<b) (fit : b*t.e<L) :
    ∃ (w : R → Stripe t) (D : R), Motion w D ∧ (w 0).v=a ∧ (w 1).v=b ∧
      ∀ y, Inside 1 y → (w y).L=L ∧ (w y).v*t.e+(w y).t=L ∧ a≤(w y).v ∧ (w y).v≤b := by
  classical
  let v := fun y : R => if Inside 1 y then a+(b-a)*y else a
  have bound (y : R) : a≤v y ∧ v y≤b := by
    unfold v
    split
    · next h =>
      have := mul_nonneg (show 0≤b-a by grind) h.1
      have := mul_le_mul_of_nonneg_left h.2 (show 0≤b-a by grind)
      grind
    grind
  have ex (y : R) : ∃ w : Stripe t, w.v=v y ∧ w.t=L-v y*t.e ∧ w.L=L := by
    have := mul_le_mul_of_nonneg_right (bound y).2 (le_of_lt t.ep)
    exact existsStripe t (le_of_lt kp) (lt_of_lt_of_le ap (bound y).1) (by grind) (by grind)
  let w := fun y => Classical.choose (ex y)
  have s (y : R) : (w y).v=v y ∧ (w y).t=L-v y*t.e ∧ (w y).L=L := Classical.choose_spec (ex y)
  have dp := mul_pos (show 0<b-a by grind) t.ep
  refine ⟨w,(b-a)*t.e,⟨dp,kp,fun y z _ _ => (s y).2.2.trans (s z).2.2.symm,?_⟩,?_,?_,?_⟩
  · intro y z i j l
    have := mul_nonneg (le_of_lt dp) (show 0≤z-y by grind)
    rw [(s y).1,(s z).1,(s y).2.1,(s z).2.1]
    unfold v;rw [if_pos i,if_pos j];grind
  · rw [(s 0).1];unfold v;split <;> grind
  · rw [(s 1).1];unfold v;rw [if_pos (show Inside 1 (1:R) from ⟨zero_le_one,le_refl _⟩)];grind
  intro y _
  rw [(s y).1,(s y).2.1]
  exact ⟨(s y).2.2,by grind,bound y⟩
#print axioms build
end Stripe
end Tip
end Correct
