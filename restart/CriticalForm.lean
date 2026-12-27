import CriticalCalc
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

variable {n k : Nat} {p : Bool}

/-- Exactly n Horner slots, i.e. degree at most n-1. In the true
    mode every coefficient is strictly positive. -/
inductive Form (p : Bool) : Nat → (R → R) → Prop
| zero : Form p 0 (fun _ => 0)
| step {n : Nat} {f : R → R} {a : R} (condition : p = true → 0 < a)
    (tail : Form p n f) : Form p (n+1) (fun x => a + x*f x)

theorem Form.expr (h : Form p n f) : Expr f := by
  induction h with
  | zero => exact Expr.const _
  | step _ _ ih => exact (Expr.const _).add (Expr.id.mul ih)

theorem Form.sign (h : Form true n f) (x : R) (hx : 0 ≤ x) :
    0 ≤ f x ∧ (0 < n → 0 < f x) := by
  induction h with
  | zero => exact ⟨by grind, by intro h; omega⟩
  | step cond _ ih =>
    have := cond rfl
    have := mul_nonneg hx ih.1
    grind

theorem Form.weight (h : Form p n f) (d : Diff f g) (c : R) (hc : 0 < c) :
    Form p n (fun x => c*f x + x*g x) := by
  induction h generalizing g c with
  | zero =>
    have e := d.unique (Diff.const 0)
    have eq : (fun x => c*0+x*g x) = (fun _ => 0) := by
      funext x; have := e x; grind
    rw [eq]
    exact Form.zero
  | @step n f a cond tail ih =>
    obtain ⟨v,_,dv⟩ := tail.expr.diff
    have e := d.unique ((Diff.const a).add (Diff.id.mul dv))
    have h := ih dv (c+1) (by have := zero_lt_one (R:=R); grind)
    have t : (fun x => c*(a+x*f x)+x*g x) =
        (fun x => c*a+x*((c+1)*f x+x*v x)) := by
      funext x
      rw [e x]
      grind
    rw [t]
    exact Form.step (fun h => mul_pos hc (cond h)) h

theorem Form.deriv (h : Form p (n+1) f) (d : Diff f g) : Form p n g := by
  cases h with
  | @step n f a cond tail =>
    obtain ⟨v,_,dv⟩ := tail.expr.diff
    have e := d.unique ((Diff.const a).add (Diff.id.mul dv))
    have t : g = (fun x => 1*f x+x*v x) := by
      funext x; rw [e x]; grind
    rw [t]
    exact tail.weight dv 1 zero_lt_one

theorem Form.const (h : Form p 1 f) : ∃ a, f = fun _ => a := by
  cases h with
  | @step _ _ a cond tail =>
    cases tail
    exact ⟨a,by funext x; grind⟩

theorem Form.zeroDegree (h : Form p 0 f) : f = fun _ => 0 := by cases h; rfl

theorem Form.general (h : Minimal.Series n f) : Form false n f := by
  induction h with
  | zero => exact Form.zero
  | step _ _ ih => exact Form.step (by simp) ih
end Critical
