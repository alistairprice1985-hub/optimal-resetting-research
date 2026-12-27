import ArborCut
import RegProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

def par (t x : R) := x*(t-x)
def bump (t x : R) := par t x*(t^2+par t x)
def tangent (t x : R) := (t-2*x)*(t^2+2*par t x)

theorem primitivePar (hc : CompleteUnit R) (t : R) :
    Pr t (par t) (fun x => t-2*x) := by
  have p := Pr.ident (L:=t) hc
  have q := (Pr.const (L:=t) hc t).minus p hc
  have r := p.product q hc
  rw [show flux (fun x => x) (fun x => t-x) (fun _ => (1:R)) (fun _ => 0-1) =
      (fun x => t-2*x) by funext y; unfold flux; grind] at r
  exact r

theorem primitiveBump (hc : CompleteUnit R) (t : R) :
    Pr t (bump t) (tangent t) ∧ Pr t (tangent t) (fun x => -(12*par t x)) := by
  have p := primitivePar hc t
  have r := p.product ((Pr.const hc (t^2)).plus p hc) hc
  have q := ((Pr.const (L:=t) hc t).minus ((Pr.ident hc).scale hc 2) hc).product
    ((Pr.const hc (t^2)).plus (p.scale hc 2) hc) hc
  constructor
  · unfold bump tangent
    rw [show flux (par t) (fun x => t^2+par t x) (fun x => t-2*x)
      (fun x => 0+(t-2*x))=(fun x => (t-2*x)*(t^2+2*par t x)) by
        funext y; unfold flux; grind] at r
    exact r
  unfold tangent
  rw [show flux (fun x => t-2*x) (fun x => t^2+2*par t x) (fun _ => 0-2*1)
    (fun x => 0+2*(t-2*x))=(fun x => -(12*par t x)) by
      funext y; unfold flux par; grind] at q
  exact q

end Arbor
