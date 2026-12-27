import BrouwerPositive
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}

variable {Q T : Nat → Nat → R}

def form (n : Nat) (Q : Nat → Nat → R) (X : Nat → R) :=
  mass n (fun i => mass n (fun j => Q i j * X i * X j))

theorem form_cont (n : Nat) (Q : Nat → Nat → R) : Scalar n A (form n Q) := by
  unfold form; apply Scalar.massC; intro i l; apply Scalar.massC; intro j m
  exact ((Scalar.const _).mul (Scalar.coord i l)).mul (Scalar.coord j m)

theorem mass_scale {t : R} (h : ∀ i, i<n → X i=t*Y i) : mass n X=t*mass n Y := by
  induction n with
  | zero => rw [mass,mass]; grind
  | succ n ih =>
    rw [mass,mass,h n (by omega),ih (fun i l => h i (by omega))]; grind

theorem form_scale (n : Nat) (Q : Nat → Nat → R) (X : Nat → R) (t : R) :
    form n Q (fun i => t*X i)=t*t*form n Q X := by
  unfold form; apply mass_scale; intro i _; apply mass_scale; intro j _; grind

theorem formRadial (q : ∀ X, Supported n X → 0≤form n Q X) : Radial n (form n Q) :=
  Radial.quadratic q (fun X _ t => form_scale n Q X t)

theorem quadratic (hc : CompleteUnit R) (p : 0<b)
    (pd : Definite n (form n Q))
    (cont : ContinuousOn n (Ball n (form n Q) b) F)
    (maps : ∀ X, Ball n (form n Q) b X → Ball n (form n Q) b (F X)) :
    ∃ X, Ball n (form n Q) b X ∧ F X=X := by
  refine positiveBall hc p (form_cont n Q) (formRadial ?_) pd cont maps
  intro X h
  by_cases k : ∃ i, i<n ∧ X i≠0
  · exact le_of_lt (pd X h k)
  have e : (fun i => (0:R)*X i)=X := by
    funext i; rw [Semiring.zero_mul]
    by_cases l : i<n
    · apply Classical.byContradiction; intro g
      exact k ⟨i,l,fun q => g q.symm⟩
    exact (h _ (by omega)).symm
  have j := form_scale n Q X 0; rw [e] at j; grind

def PairBall (n : Nat) (Q T : Nat → Nat → R) (b : R) (X : Nat → R) :=
  Supported n X ∧ form n Q X≤b ∧ form n T X≤b

/-- Normalize each quadratic form by its desired positive bound to use
b = 1. Only the intersection needs to be bounded. -/
theorem twoQuadratic (hc : CompleteUnit R) (p : 0<b)
    (q : ∀ X, Supported n X → 0≤form n Q X) (t : ∀ X, Supported n X → 0≤form n T X)
    (joint : ∀ X, Supported n X → (∃ i, i<n ∧ X i≠0) → 0<form n Q X ∨ 0<form n T X)
    (cont : ContinuousOn n (PairBall n Q T b) F)
    (maps : ∀ X, PairBall n Q T b X → PairBall n Q T b (F X)) :
    ∃ X, PairBall n Q T b X ∧ F X=X := by
  let V := fun X => top (form n Q X) (form n T X)
  have pd : Definite n V := by
    intro X s z; have := joint X s z
    unfold V top; grind
  have eq : PairBall n Q T b=Ball n V b := by
    funext X; apply propext
    unfold PairBall Ball V top; grind
  rw [eq] at cont maps ⊢
  exact positiveBall hc p ((form_cont _ _).topC (form_cont _ _))
    ((formRadial q).max (formRadial t)) pd cont maps

#print axioms quadratic
#print axioms twoQuadratic
end Brouwer
