import SwitchBMBinary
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


inductive Horner : Nat → (R → R → R) → (R → R) → Prop
| nil {u : R → R} (a : Nice u) : Horner 0 (fun _ => u) u
| step {n : Nat} {F : R → R → R} {u f : R → R}
    (a : Nice f) (p : Horner n F u) : Horner (n+1) (fun x s => f s+x*F x s) u

namespace Horner

theorem family (p : Horner n F u) : Pair F := by
  induction p with
  | nil a => exact .row a
  | step a _ ih => exact (Pair.row a).add ((Pair.col Nice.id).mul ih)

theorem lead (p : Horner n F u) : Nice u := by
  induction p with
  | nil a => exact a
  | step _ _ ih => exact ih

theorem sub (p : Horner n F u) (q : Horner n G v) :
    Horner n (fun x s => F x s-G x s) (fun s => u s-v s) := by
  induction p generalizing G v with
  | nil a => cases q with | nil b => exact .nil (a.sub b)
  | @step n F u f a p ih =>
    cases q with
    | @step _ G v g b q =>
      have h := (ih q).step (a.sub b)
      rw [show (fun x s => f s+x*F x s-(g s+x*G x s))=
          (fun x s => f s-g s + x*(F x s-G x s)) by funext; grind]
      exact h

theorem scale (p : Horner n F u) (b : Nice g) :
    Horner n (fun x s => g s * F x s) (fun s => g s*u s) := by
  induction p with
  | nil a => exact .nil (b.mul a)
  | @step n F u f a _ ih =>
    rw [show (fun x s => g s*(f s+x*F x s))=
          (fun x s => g s*f s + x*(g s*F x s)) by funext; grind]
    exact ih.step (b.mul a)

theorem raise (p : Horner n F u) : Horner (n+1) F (fun _ => 0) := by
  induction p with
  | @nil u a =>
    have h := (Horner.nil (Nice.const (0:R))).step a
    rw [show (fun _ => u)=(fun x s => u s+x*0) by funext; grind]
    exact h
  | step a _ ih => exact .step a ih

theorem shift (p : Horner n F u) : Horner (n+1) (fun x s => x*F x s) u := by
  rw [show (fun x s => x*F x s)=(fun x s => 0+x*F x s) by funext; grind]
  exact .step (.const _) p

theorem derivative (p : Horner n F u) : Horner n (ds F) (der u) := by
  induction p with
  | nil a => exact .nil a.d
  | @step n F u f a p ih =>
    have eq : ds (fun x s => f s+x*F x s)=
        (fun x s => der f s+x*ds F x s) := by
      funext x; unfold ds
      rw [a.dAdd ((Nice.const x).mul (p.family.sec x)),(p.family.sec x).dScale x]
    rw [eq]; exact ih.step a.d

theorem quotient (p : Horner (n+1) F u) (a : R) (s : R) :
    ∃ G, Horner n G u ∧ ∀ x, F x s-F a s=(x-a)*G x s := by
  induction n generalizing F with
  | zero =>
    cases p with
    | step b p =>
      cases p with
      | nil m => exact ⟨_,.nil m,by intros; grind⟩
  | succ n ih =>
    cases p with
    | @step _ T _ _ _ p =>
      obtain ⟨G,q,h⟩ := ih p
      refine ⟨_,q.step (p.family.sec a),?_⟩
      intro x
      have := congrArg (·*x) (h x)
      grind

theorem roots (p : Horner n F u) (l : u s≠0) {xs : List R}
    (o : xs.Pairwise (· < ·)) (z : ∀ x∈xs, F x s=0) : xs.length≤n := by
  induction n generalizing F xs with
  | zero =>
    cases p
    cases xs with
    | nil => simp
    | cons x xs => exact False.elim (l (z x (by simp)))
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      obtain ⟨q,h⟩ := List.pairwise_cons.mp o
      obtain ⟨G,p,m⟩ := p.quotient a s
      apply Nat.succ_le_succ
      apply ih p h
      intro x b
      have := q _ b
      have := m x
      have := z a (by simp)
      have := z x (by simp [b])
      apply Design.cancelR (show 0<x-a by grind); grind

end Horner
#print axioms Horner.roots
end Switch.BM
