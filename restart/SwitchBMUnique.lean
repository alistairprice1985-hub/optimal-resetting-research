import SwitchBMFinite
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
open FirstStep
variable {μ ν : List (R × R)}


theorem Exponential.diff (e : Exponential E) : Diff E E := by
  have h := e.linear 1
  simp only [Semiring.one_mul] at h
  exact h

theorem odeUnique (hc : CompleteUnit R) (e : Exponential E)
    (z : f 0=1) (d : Diff f f) : f=E := by
  have n : Nice f := .eig 1 (by simpa only [Semiring.one_mul] using d)
  have k : Nice (heat E 1) := (Pair.heat e).sec _
  let u := fun x => f x*heat E 1 x
  have j : Nice u := n.mul k
  have v : ∀ x, der u x=0 := by
    intro x
    have y : der (heat E 1)=(fun x => -1*heat E 1 x) := derEq (e.linear _)
    unfold u
    rw [n.dMul k,derEq d,y]; grind
  have same (a b : R) (l : a<b) : u a=u b := by
    obtain ⟨x,_,_,w⟩ := meanValue hc l j
    rw [v] at w; grind
  have o : u 0=1 := by
    unfold u heat; rw [z,show (-1:R)*0=0 by grind,e.zero]; grind
  funext x
  have w : u x=1 := by
    by_cases h : x<0
    · rw [same _ _ h,o]
    by_cases l : x=0
    · rw [l,o]
    rw [←same 0 x (by grind),o]
  unfold u heat at w
  rw [show -1*x= -x by grind] at w
  have := e.inverse x
  grind

theorem unique (hc : CompleteUnit R) (e : Exponential E) (p : Exponential f) :
    f=E := odeUnique hc e p.zero p.diff

#print axioms unique
end Switch.BM
