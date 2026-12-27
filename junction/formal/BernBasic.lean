import RegBasis
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


/-- Recursive evaluation by interpolation between the two shifted tables. -/
def B (f : Nat → R) : Nat → R → R
  | 0, _ => f 0
  | n+1, y => (1-y)*B f n y + y*B (fun j => f (j+1)) n y

theorem atZero (f : Nat → R) (n : Nat) : B f n 0 = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [B, ih]; grind

theorem atOne (f : Nat → R) (n : Nat) : B f n 1 = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [B, ih (fun j => f (j+1))]; grind

theorem linear (f g : Nat → R) (n : Nat) (y a b : R) :
    B (fun i => a*f i+b*g i) n y = a*B f n y+b*B g n y := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [B, ih, ih (fun i => f (i+1)) (fun i => g (i+1))]
    simp only [B]; grind

theorem range (p : 0≤y) (q : y≤1) (l : ∀ i, i≤n → a≤f i ∧ f i≤b) :
    a≤B f n y ∧ B f n y≤b := by
  induction n generalizing f with
  | zero => exact l 0 (by omega)
  | succ n ih =>
    have u := ih (f:=f) (fun i h => l i (by omega))
    have v := ih (f:=fun i => f (i+1)) (fun i h => l _ (by omega))
    have s : 0≤1-y := by grind
    have := mul_le_mul_of_nonneg_left u.1 s
    have := mul_le_mul_of_nonneg_left v.1 p
    have := mul_le_mul_of_nonneg_left u.2 s
    have := mul_le_mul_of_nonneg_left v.2 p
    rw [B]; grind

theorem uniform (p : 0≤y) (q : y≤1)
    (l : ∀ i, i≤n → -e≤f i-g i ∧ f i-g i≤e) :
    -e≤B f n y-B g n y ∧ B f n y-B g n y≤e := by
  have z := range (f:=fun i => 1*f i+(-1)*g i) (n:=n)
    (a:=-e) (b:=e) p q (by intro i hi; have := l i hi; grind)
  rw [linear] at z; grind

inductive Polynomial : (R → R) → Prop
  | const (c : R) : Polynomial (fun _ => c)
  | ident : Polynomial (fun x => x)
  | add {f g : R → R} : Polynomial f → Polynomial g → Polynomial (fun x => f x+g x)
  | mul {f g : R → R} : Polynomial f → Polynomial g → Polynomial (fun x => f x*g x)

theorem polynomial (f : Nat → R) (n : Nat) (c : R) : Polynomial (fun x => B f n (c*x)) := by
  induction n generalizing f with
  | zero => exact .const _
  | succ n ih =>
    have u : Polynomial (fun x => 1-c*x) := by
      rw [show (fun x => 1-c*x)=(fun x => 1+(-c)*x) by funext; grind]
      exact .add (.const _) (.mul (.const _) .ident)
    exact .add (.mul u (ih f)) (.mul (.mul (.const _) .ident) (ih (fun j => f (j+1))))

theorem Polynomial.reg (hc : CompleteUnit R) (X : R) (p : Polynomial w) : Reg X w := by
  induction p with
  | const c => exact regularC c
  | ident => exact (Pr.ident hc).reg hc
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

end Bern

