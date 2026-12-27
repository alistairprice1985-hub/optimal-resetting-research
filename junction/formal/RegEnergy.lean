import RegFlow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open InverseArm
variable {β q : R → R} {Z : R}
namespace Flow
variable (p : Flow n β r Z g q)

include p
theorem qOK (hc : CompleteUnit R) : Reg n q := p.one.reg hc
theorem gOK (hc : CompleteUnit R) : Reg n g := p.two.reg hc

theorem cum (hc : CompleteUnit R) (hx : Inside n x) : q x=1-(dar hc n).A 0 x g := by
  have j := p.one.eqn x hx
  have e : (fun t => -g t)=(fun t => (-1)*g t) := by funext t; grind
  rw [p.unit,e,(p.gOK hc).scaleI hc (-1) hx] at j
  rw [dar_apply hc (p.gOK hc) (le_trans hx.1 hx.2)]; grind

theorem squareQ (hc : CompleteUnit R) (hx : Inside n x) :
    q x^2=2*(dar hc n).A x n (fun t => g t*q t) := by
  have h := ((p.one.product p.one hc).scale hc (-1)).delta
    ((Pr.primitive ((p.gOK hc).mul (p.qOK hc)) hc).scale hc 2) hc hx.1 hx.2 (le_refl _)
      (by intro t _ _; unfold flux wt; grind)
  rw [p.finish] at h
  change q x^2=2*(I (wt g q) n-I (wt g q) x)
  grind

theorem squareG (hc : CompleteUnit R) (b : Reg n β) (hx : Inside n x) :
    g x^2-g n^2=2*r*(dar hc n).A x n (fun t => β t*(g t*q t)) := by
  have h := ((p.two.product p.two hc).scale hc (-1)).delta
    ((Pr.primitive (b.mul ((p.gOK hc).mul (p.qOK hc))) hc).scale hc (2*r))
    hc hx.1 hx.2 (le_refl _) (by intro t _ _; unfold flux wt; grind)
  change g x^2-g n^2=2*r*(I (wt β (wt g q)) n-I (wt β (wt g q)) x)
  grind

theorem energy (hc : CompleteUnit R) (hn : 0 ≤ n) (b : Reg n β) :
    Z=(dar hc n).mass g+r*(dar hc n).potential β q := by
  have a := Pr.primitive ((p.gOK hc).mul (p.gOK hc)) hc
  have t := Pr.primitive (b.mul ((p.qOK hc).mul (p.qOK hc))) hc
  have y := ((p.two.product p.one hc).scale hc (-1)).delta
    (a.plus (t.scale hc r) hc) hc (le_refl _) hn (le_refl _)
    (by intro i _ _; unfold flux wt; grind)
  rw [p.unit,p.left,p.finish] at y
  change Z=I (wt g g) n-I (wt g g) 0+r*(I (wt β (wt q q)) n-I (wt β (wt q q)) 0)
  grind

#print axioms energy
end Flow

end Short.RI
