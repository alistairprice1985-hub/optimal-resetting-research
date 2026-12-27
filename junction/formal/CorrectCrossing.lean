import CorrectMotion
import CorrectCriterion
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
namespace Stripe
variable {t : Tip R} (a : Stripe t)
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R}
variable (f : PathParts b c k P S Y U W A)
open Short.Vol Gate
theorem crossing {w : R → Stripe t} {D d : R} (m : Motion w D) (p : Lens b c P S Y U W A k)
    (dp : 0<d) (ds : d<384)
    (left : ∀ r, Inside 384 r → Winner ((w 0).cost b c P S Y U) r → r<d)
    (right : ∀ r, Inside 384 r → Winner ((w 1).cost b c P S Y U) r → d<r)
    (gap : ∀ y, Inside 1 y → ¬Winner ((w y).cost b c P S Y U) d) :
    ∃ y r s, Inside 1 y ∧ r<d ∧ d<s ∧ s≤384 ∧ CoMin (contestRaw w P S Y U y) r s ∧
      Winner ((w y).cost b c P S Y U) r := by
  obtain ⟨_,j⟩ := lane m p
  obtain ⟨y,r,s,i,l,u,n,h,z⟩ := j.criterion t.seg.complete dp ds
    (fun r e v => left r e (((w 0).winner p.part).mpr v))
    (fun r e v => right r e (((w 1).winner p.part).mpr v))
    (fun y i v => gap y i (((w y).winner p.part).mpr v))
  exact ⟨y,r,s,i,l,u,n,⟨h.1,lt_trans l u,le_antisymm (h.2 s z.1) (z.2 r h.1),z.2⟩,
    ((w y).winner p.part).mpr h⟩
#print axioms crossing
end Stripe
end Tip
end Correct
