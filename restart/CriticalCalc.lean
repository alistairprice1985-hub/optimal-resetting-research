import Compact
import Minimal

open Std Lean.Grind Lean.Grind.OrderedRing Upper
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Exact first-order expansion with bounded quadratic remainder. -/
def Diff (f g : R → R) : Prop :=
  ∀ x, ∃ u : Fn R, Bdd u ∧ ∀ h, f (x+h) = f x + h*(g x + h*u 0 h)

/-- Polynomial expressions with no degree restriction. -/
inductive Expr : (R → R) → Prop
  | const (a : R) : Expr (fun _ => a)
  | id : Expr (fun x => x)
  | add {f g : R → R} : Expr f → Expr g → Expr (fun x => f x + g x)
  | mul {f g : R → R} : Expr f → Expr g → Expr (fun x => f x * g x)

variable {f g u v : R → R}

theorem Diff.eq (d : Diff f g) (h : ∀ x, g x = v x) : Diff f v :=
  (show g = v from funext h) ▸ d

theorem Diff.const (a : R) : Diff (fun _ => a) (fun _ => 0) :=
  fun _ => ⟨_,Bdd.const 0,by intros; grind⟩

theorem Diff.id : Diff (fun x : R => x) (fun _ => 1) :=
  fun _ => ⟨_,Bdd.const 0,by intros; grind⟩

theorem Diff.add (d : Diff f g) (e : Diff u v) :
    Diff (fun x => f x + u x) (fun x => g x + v x) := by
  intro x
  obtain ⟨a,ha,A⟩ := d x
  obtain ⟨b,hb,B⟩ := e x
  refine ⟨_,ha.add hb,?_⟩
  intro h
  dsimp only
  rw [A,B]
  grind

theorem Diff.sub (d : Diff f g) (e : Diff u v) :
    Diff (fun x => f x - u x) (fun x => g x - v x) := by
  intro x
  obtain ⟨a,ha,A⟩ := d x
  obtain ⟨b,hb,B⟩ := e x
  refine ⟨_,ha.add hb.neg,?_⟩
  intro h
  dsimp only
  rw [A,B]
  grind

theorem Diff.mul (d : Diff f g) (e : Diff u v) :
    Diff (fun x => f x*u x) (fun x => g x*u x+f x*v x) := by
  intro x
  obtain ⟨a,ha,A⟩ := d x
  obtain ⟨b,hb,B⟩ := e x
  have ad := (Bdd.const (g x)).add (Bdd.rate.mul ha)
  have bd := (Bdd.const (v x)).add (Bdd.rate.mul hb)
  refine ⟨_,((ha.mul (Bdd.const (u x))).add (hb.mul (Bdd.const (f x)))).add
    (ad.mul bd),?_⟩
  intro h
  dsimp only
  rw [A,B]
  grind

theorem Diff.unique (d : Diff f g) (e : Diff f v) (x : R) : g x = v x := by
  obtain ⟨a,ha,A⟩ := d x
  obtain ⟨b,hb,B⟩ := e x
  have z : g x-v x = 0 := by
    apply fermat (t:=(0:R)) (by grind) zero_le_one zero_lt_one (ha.add hb.neg)
    intro h _ _
    have := (A h).symm.trans (B h)
    grind
  grind

theorem Diff.regular (d : Diff f g) : Minimal.Regular f := by
  intro x
  obtain ⟨a,ha,A⟩ := d x
  exact ⟨_,(Bdd.const (g x)).add (Bdd.rate.mul ha),A⟩

theorem Expr.sub (d : Expr f) (e : Expr u) : Expr (fun x => f x-u x) := by
  have h : (fun x => f x-u x) = (fun x => f x+(-1)*u x) := by funext x; grind
  rw [h]
  exact d.add ((Expr.const _).mul e)

theorem Expr.diff (hf : Expr f) : ∃ g, Expr g ∧ Diff f g := by
  induction hf with
  | const a => exact ⟨_,Expr.const _,Diff.const a⟩
  | id => exact ⟨_,Expr.const _,Diff.id⟩
  | add _ _ i j =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,d⟩ := j
    exact ⟨_,a.add c,b.add d⟩
  | mul u v i j =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,d⟩ := j
    exact ⟨_,(a.mul v).add (u.mul c),b.mul d⟩

theorem Expr.comp (hf : Expr f) (hu : Expr u) : Expr (fun x => f (u x)) := by
  induction hf with
  | const => exact Expr.const _
  | id => exact hu
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Expr.regular (hf : Expr f) : Minimal.Regular f := by
  obtain ⟨_,_,d⟩ := hf.diff
  exact d.regular

theorem Expr.pow (hf : Expr f) (n : Nat) : Expr (fun x => f x^n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact Expr.const _
  | succ n ih => simp only [Semiring.pow_succ]; exact ih.mul hf

theorem lin (a : R) : Expr (fun x => x-a) := Expr.id.sub (Expr.const a)
theorem dlin (a : R) : Diff (fun x => x-a) (fun _ => 1) := by
  apply (Diff.id.sub (Diff.const a)).eq
  intros; grind

theorem dpow (a : R) (k : Nat) : Diff (fun x => (x-a)^(k+1))
    (fun x => ((k:R)+1)*(x-a)^k) := by
  induction k with
  | zero =>
    simp only [Semiring.natCast_zero, Semiring.pow_succ, Semiring.pow_zero]
    intro x; exact ⟨_,Bdd.const 0,by intros; grind⟩
  | succ k ih =>
    have e : (fun x => (x-a)^(k+1+1)) = (fun x => (x-a)^(k+1)*(x-a)) := by
      funext x; rw [Semiring.pow_succ]
    rw [e]
    apply (ih.mul (dlin a)).eq
    intro x
    rw [Semiring.natCast_succ,Semiring.pow_succ]
    grind
end Critical
