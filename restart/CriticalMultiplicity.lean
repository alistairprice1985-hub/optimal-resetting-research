import CriticalCalc
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

variable {n k : Nat}

/-- Vanishing to order at least k, after multiplying by a polynomial
    nonzero at a. For a polynomial f this is ordinary root multiplicity. -/
def Mult (f : R → R) (a : R) (k : Nat) : Prop :=
  ∃ l h, Expr l ∧ Expr h ∧ l a ≠ 0 ∧ ∀ x, l x*f x = (x-a)^k*h x

theorem Mult.root (hf : Mult f a (k+1)) : f a = 0 := by
  obtain ⟨l,h,_,_,ne,e⟩ := hf
  apply Minimal.cancel ne
  rw [e,Semiring.pow_succ]
  grind

theorem simple (hf : Expr f) (ha : f a = 0) : Mult f a 1 := by
  have div : ∀ p : R → R, Expr p → ∃ u, Expr u ∧ ∀ x, p x = p a + (x-a)*u x := by
    intro p h
    induction h with
    | const c => exact ⟨_,Expr.const 0,by intros; grind⟩
    | id => exact ⟨_,Expr.const 1,by intros; grind⟩
    | add _ _ i j =>
      obtain ⟨u,eu,e⟩ := i
      obtain ⟨v,ev,d⟩ := j
      refine ⟨_,eu.add ev,?_⟩
      intro x; have := e x; have := d x; grind
    | @mul p q ep _ i j =>
      obtain ⟨u,eu,e⟩ := i
      obtain ⟨v,ev,d⟩ := j
      refine ⟨_,(ep.mul ev).add (eu.mul (Expr.const (q a))),?_⟩
      intro x; dsimp only; rw [e x,d x]; grind
  obtain ⟨u,eu,e⟩ := div f hf
  refine ⟨_,u,Expr.const 1,eu,by have := zero_lt_one (R:=R); grind,?_⟩
  intro x
  rw [e x,ha,Semiring.pow_succ,Semiring.pow_zero]
  grind

/-- If (f/q)' = c*g/q² and both q and c are nonvanishing locally,
    a multiple root of f forces one fewer order of vanishing in g. -/
theorem drop {q dq c df : R → R} (hf : Mult f a (k+1))
    (d : Diff f df) (eq : Expr q) (edq : Expr dq) (ec : Expr c) (ca : c a ≠ 0)
    (link : ∀ x, c x * g x = df x*q x - f x*dq x) :
    Mult g a k := by
  obtain ⟨l,h,el,eh,ne,e⟩ := hf
  obtain ⟨dl,edl,dL⟩ := el.diff
  obtain ⟨dh,edh,dH⟩ := eh.diff
  have e' : (fun x => l x*f x) = (fun x => (x-a)^(k+1)*h x) := funext e
  have d' := (dpow a k).mul dH
  rw [←e'] at d'
  have d0 := (dL.mul d).unique d'
  let w := fun x => ((k:R)+1)*h x+(x-a)*dh x
  have ew : Expr w := ((Expr.const _).mul eh).add ((lin a).mul edh)
  refine ⟨_,_,el.mul (el.mul ec),
    (((el.mul eq).mul ew).sub (((edl.mul eq).add (el.mul edq)).mul ((lin a).mul eh))),?_,?_⟩
  · exact fun z => ca (Minimal.cancel ne (Minimal.cancel ne z))
  intro x
  have E := e x
  have J := d0 x
  rw [Semiring.pow_succ] at E J
  have step : l x*df x = (x-a)^k*w x-dl x*f x := by unfold w; grind
  calc
    _ = l x*q x*(l x*df x) - (l x*dq x)*(l x*f x) := by
      have := link x
      grind
    _ = l x*q x*((x-a)^k*w x) - (dl x*q x + l x*dq x)*(l x*f x) := by
      rw [step]
      grind
    _ = _ := by rw [E]; grind
end Critical
