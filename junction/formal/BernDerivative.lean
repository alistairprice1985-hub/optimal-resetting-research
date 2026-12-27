import BernBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.RI
namespace Bern
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {s t x y a b c e d X K h : R} {w v : R → R} {f g : Nat → R}


def diff (f : Nat → R) (i : Nat) := f (i+1)-f i

theorem difference (f : Nat → R) (n : Nat) (y : R) :
    B (diff f) n y = B (fun j => f (j+1)) n y-B f n y := by
  rw [show diff f = (fun j => 1*f (j+1)+(-1)*f j) by funext; unfold diff; grind,
    linear (fun j => f (j+1)) f]
  grind

def slope (f : Nat → R) (n : Nat) (c x : R) :=
  (n:R)*c*B (diff f) (n-1) (c*x)

theorem slope_rec (f : Nat → R) (n : Nat) (c x : R) :
    slope f (n+1) c x =
    (1-c*x)*slope f n c x - c*B f n (c*x)
    + (c*x*slope (fun j => f (j+1)) n c x + c*B (fun j => f (j+1)) n (c*x)) := by
  unfold slope
  rw [Nat.succ_sub_one, Semiring.natCast_succ]
  have a := difference f n (c*x)
  have b : (n:R)*B (diff f) n (c*x) =
      (n:R)*((1-c*x)*B (diff f) (n-1) (c*x) +
      c*x*B (diff (fun j => f (j+1))) (n-1) (c*x)) := by
    cases n with
    | zero => rw [Semiring.natCast_zero]; grind
    | succ n => rfl
  rw [show ((n:R)+1)*c*B (diff f) n (c*x) =
    c*((n:R)*B (diff f) n (c*x))+c*B (diff f) n (c*x) by grind, b, a]
  grind

theorem derivative (hc : CompleteUnit R) (X : R) (f : Nat → R) (n : Nat) (c : R) :
    Pr X (fun x => B f n (c*x)) (slope f n c) := by
  induction n generalizing f with
  | zero =>
    rw [show slope f 0 c = (fun _ => 0) by funext; unfold slope; rw [Semiring.natCast_zero]; grind]
    exact Pr.const hc (f 0)
  | succ n ih =>
    have a := (Pr.ident (L:=X) hc).scale hc c
    have b := (Pr.const (L:=X) hc 1).minus a hc
    have d := (b.product (ih f) hc).plus (a.product (ih (fun j => f (j+1))) hc) hc
    suffices w : (fun x => flux (fun t => 1-c*t) (fun t => B f n (c*t))
        (fun _ => 0-c*1) (slope f n c) x +
        flux (fun t => c*t) (fun t => B (fun j => f (j+1)) n (c*t))
        (fun _ => c*1) (slope (fun j => f (j+1)) n c) x) = slope f (n+1) c by
      rw [←w]
      exact d
    funext x
    rw [slope_rec]
    unfold flux; grind

end Bern

