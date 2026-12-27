import CorrectPhysical
import TaylorOffset
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
open Short.Taylor
variable {φ W : R → Jet R} {A : Nat → R} {w : R}

theorem rmono (hc : CompleteUnit R) (a : ShortArm φ p) (l : 0 ≤ s) (u : s ≤ b) :
    s*(φ s).v ≤ b*(φ b).v := by
  apply monotone hc (Short.D.id.mul a.diff) l u
  intro r i j
  have h := le_trans l (le_of_lt i)
  have t := a.slope hc h
  have z := (a.tail r h).dec
  apply (mul_le_mul_iff_of_pos_left a.hp).mp
  grind

theorem remainderSeries (hc : CompleteUnit R) (a : ShortArm φ p) (e : Entire A)
    (f : Represents A (fun r => (W r).v)) (u : w ≤ A 2) :
    ∃ F : R → R,
      (∀ r, 0 ≤ r → (W r).v*(φ r).v=(A 0+A 1*r+w*r^2)*(φ r).v+F r) ∧
      ∀ r s, 0 ≤ r → r ≤ s → F r ≤ F s := by
  obtain ⟨P,j⟩ := e.offset.represent hc
  obtain ⟨Q,k⟩ := e.offset.offset.represent hc
  obtain ⟨H,g⟩ := e.offset.offset.offset.realize hc
  let rem := fun r => A 2-w+r*(H r).v
  refine ⟨fun r => (r*(φ r).v)*(r*rem r),?_,?_⟩
  · intro r hr
    have z := transferOffset e f j hr
    rw [transferOffset e.offset j k hr,transferOffset e.offset.offset k g.val hr] at z
    simp only [shift,Nat.reduceAdd] at z
    rw [z]
    unfold rem
    grind
  intro r s l t
  have h := (g.signs r l).2.1
  have v := mul_nonneg l h
  have i : 0 ≤ rem r := by unfold rem; grind
  have hm : (H r).v ≤ (H s).v :=
    monotone hc g.curve.diff l t (fun x u _ => (g.signs x (le_trans l (le_of_lt u))).2.2.1)
  have m : rem r ≤ rem s := by have := YLow.product l h t hm; unfold rem; grind
  exact YLow.product (mul_nonneg l (a.tail r l).nn) (mul_nonneg l i) (rmono hc a l t)
    (YLow.product l i t m)
#print axioms remainderSeries
end Correct
