import SwitchBalance
import SwitchScore
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


noncomputable def paid (z : Bool) (xs : List (Site R)) (u τ H : R) (X : Nat → R) :=
  FiniteChain.withDelay (graph z xs u τ H X) (states z xs) (point R) 0

namespace Safe
variable (g : Safe z xs u τ H X) (sm : 1000*(mass xs+H)≤1)
include g

theorem goodGraph (i k : Nat) : Good (graph z xs u τ H X i k) := Good.const _
theorem goodPoint (i : Nat) : Good (point R i) := Good.const _

theorem paidPos (cp : 0<c) (l : 0≤r) : 0<8*u*paid z xs u τ H X c r := by
  have := g.up
  unfold paid; rw [FiniteChain.withDelay_eq]
  have := mul_nonneg l (le_of_lt cp)
  exact mul_pos (by grind) (mul_pos (by grind) (g.activePos l))

include sm

theorem inverse (cp : 0<c) (l : 0≤r) :
    score xs τ H X c r*(8*u*paid z xs u τ H X c r)=1 := by
  have floor := timeBounds g.tp g.hn g.v sm l
  apply cancelR (show 0<time xs τ H r by grind)
  have e := congrArg (·*(8*u*active z xs u τ H X r))
    (scoreEq (X:=X) g.tp g.hn g.v sm cp l)
  have t := g.balance l
  unfold den at e
  rw [show paid z xs u τ H X c r=(1+r*c)*active z xs u τ H X r from FiniteChain.withDelay_eq _ _]
  grind

theorem reverse : Reverses (score xs τ H X) (paid z xs u τ H X) := by
  intro c p x y a b
  rw [dual (g.paidPos p a) (g.paidPos p b) (g.inverse sm p a) (g.inverse sm p b)]
  have := g.up
  exact mul_le_mul_iff_of_pos_left (by grind)

theorem compact (hc : CompleteUnit R) (cp : 0<c)
    (al : 0≤a) (ab : a<b) : ∃ x, a≤x ∧ x≤b ∧
      ∀ y, a≤y → y≤b → score xs τ H X c y≤score xs τ H X c x := by
  have nd := stateND z g.nd
  have norm := normal z g.nd
  have ok := g.physical
  have m := Minimal.freeze (degree _ g.goodGraph _ nd _ (Permutations.validTerms R _ nd)
     _ g.goodPoint norm).2 0
  have n := FiniteChain.productPaid (ok.denominator nd norm) (FiniteChain.lengthPositive norm) cp
  obtain ⟨x,xl,xu,best⟩ := Critical.attain hc ab n.expr (Form.general m).expr
    (fun _ h _ => ok.positiveA nd norm (le_trans al h))
  refine ⟨x,xl,xu,?_⟩
  intro y yl yu
  exact (g.reverse sm c cp y x (le_trans al yl) (le_trans al xl)).mpr (best y yl yu)
end Safe
#print axioms Safe.compact
end Switch.Design
