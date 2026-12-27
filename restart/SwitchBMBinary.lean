import SwitchBMJet
import SwitchBMDiff
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}


def heat (E : R → R) (x s : R) := E (-x*s)

noncomputable def ds (F : R → R → R) := fun x => der (F x)
noncomputable def dx (F : R → R → R) := fun x s => der (fun y => F y s) x

inductive Pair : (R → R → R) → Prop
| row {u : R → R} (h : Nice u) : Pair (fun _ s => u s)
| col {u : R → R} (h : Nice u) : Pair (fun x _ => u x)
| heat {E : R → R} (h : Exponential E) : Pair (BM.heat E)
| add {F G : R → R → R} (a : Pair F) (b : Pair G) : Pair (fun x s => F x s+G x s)
| sub {F G : R → R → R} (a : Pair F) (b : Pair G) : Pair (fun x s => F x s-G x s)
| mul {F G : R → R → R} (a : Pair F) (b : Pair G) : Pair (fun x s => F x s*G x s)

theorem mirror (E : R → R) (x s : R) : heat E x s=heat E s x := by
  unfold heat; rw [show -x*s= -s*x by grind]

theorem Nice.neg (n : Nice u) : Nice (fun x => -u x) := by
  rw [show (fun x => -u x)=(fun x => 0-u x) by funext; grind]
  exact (Nice.const 0).sub n

theorem dHeat (e : Exponential E) :
    ds (heat E)=(fun x s => -x*heat E x s) := by
  funext x; exact derEq (e.linear (-x))

theorem xHeat (e : Exponential E) :
    dx (heat E)=(fun x s => -s*heat E x s) := by
  funext x s
  unfold dx
  rw [show (fun y => heat E y s)=heat E s by funext; exact mirror _ _ _]
  change ds (heat E) s x=_
  rw [dHeat e]; dsimp only; rw [mirror]

namespace Pair
theorem transpose (n : Pair F) : Pair (fun s x => F x s) := by
  induction n with
  | row h => exact .col h
  | col h => exact .row h
  | @heat E h =>
    rw [show (fun s x => BM.heat E x s)=BM.heat E by funext; exact mirror _ _ _]
    exact .heat h
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

theorem sec (n : Pair F) (x : R) : Nice (F x) := by
  induction n with
  | row h => exact h
  | col h => exact .const _
  | heat h => exact .eig (-x) (h.linear (-x))
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

theorem first (n : Pair F) (s : R) : Nice (fun x => F x s) := n.transpose.sec s

theorem dAdd (a : Pair F) (b : Pair G) :
    ds (fun x s => F x s+G x s)=(fun x s => ds F x s + ds G x s) :=
  funext (fun x => (a.sec x).dAdd (b.sec x))
theorem xAdd (a : Pair F) (b : Pair G) :
    dx (fun x s => F x s+G x s)=(fun x s => dx F x s + dx G x s) :=
  funext (fun x => funext (fun s => congrFun ((a.first s).dAdd (b.first s)) x))

theorem dSub (a : Pair F) (b : Pair G) :
    ds (fun x s => F x s-G x s)=(fun x s => ds F x s - ds G x s) :=
  funext (fun x => (a.sec x).dSub (b.sec x))
theorem xSub (a : Pair F) (b : Pair G) :
    dx (fun x s => F x s-G x s)=(fun x s => dx F x s - dx G x s) :=
  funext (fun x => funext (fun s => congrFun ((a.first s).dSub (b.first s)) x))

theorem dMul (a : Pair F) (b : Pair G) :
    ds (fun x s => F x s*G x s)=(fun x s => ds F x s * G x s + F x s * ds G x s) :=
  funext (fun x => (a.sec x).dMul (b.sec x))
theorem xMul (a : Pair F) (b : Pair G) :
    dx (fun x s => F x s*G x s)=(fun x s => dx F x s * G x s + F x s * dx G x s) :=
  funext (fun x => funext (fun s => congrFun ((a.first s).dMul (b.first s)) x))

theorem d (a : Pair F) : Pair (ds F) := by
  induction a with
  | row h => exact .row h.d
  | @col u h =>
    rw [show ds (fun x _ => u x)=(fun _ _ => 0) by funext x; exact derEq (Diff.const _)]
    exact .row (.const _)
  | heat h => rw [dHeat h]; exact (Pair.col Nice.id.neg).mul (.heat h)
  | add u v a b => rw [u.dAdd v]; exact a.add b
  | sub u v a b => rw [u.dSub v]; exact a.sub b
  | mul u v a b => rw [u.dMul v]; exact (a.mul v).add (u.mul b)

theorem spatial (a : Pair F) : Pair (dx F) := a.transpose.d.transpose

end Pair
#print axioms Pair.d
end Switch.BM
