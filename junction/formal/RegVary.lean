import RegVariation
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
variable {β q : R → R} {Z Y : R}

theorem cost_expansion {g q t s h d b r : R} :
    g*g+s*(b*(q*q))+2*t*(s-r)*(b*(q*h))+
      t^2*(d*d+s*(b*(h*h)))-2*t*(g*d+h*(-r*(b*q))) =
    (g-t*d)*(g-t*d)+s*(b*((q+t*h)*(q+t*h))) := by grind

theorem testCost (hc : CompleteUnit R) (hs : 0 ≤ s)
    (b : Reg n β) (hp : ∀ x, Inside n x → 0 ≤ β x)
    (p : Flow n β r Z g q) (l : Flow n β s Y u v)
    (hz : 0 < z) (m : 2*z ≤ n) (t : R) :
    Y ≤ (dar hc n).mass g+s*(dar hc n).potential β q+
      2*t*(s-r)*(dar hc n).load β q z+t^2*(2*z+s*(dar hc n).weight β z) := by
  obtain ⟨d,e,f⟩ := tentTrial hc p hz m t
  have a := Pr.primitive ((p.gOK hc).mul (p.gOK hc)) hc
  have i := Pr.primitive (b.mul ((p.qOK hc).mul (p.qOK hc))) hc
  have h := hatPr hc hz n
  have j := Pr.primitive (b.mul ((p.qOK hc).mul (h.reg hc))) hc
  have k := Pr.primitive (b.mul ((h.reg hc).mul (h.reg hc))) hc
  have o := Pr.primitive (gate_reg (2*z) n) hc
  have accum := (((a.plus (i.scale hc s) hc).plus (j.scale hc (2*t*(s-r))) hc).plus
    ((o.plus (k.scale hc s) hc).scale hc (t^2)) hc).minus
    ((p.two.product h hc).scale hc (2*t)) hc
  have y := variation hc (by grind) hs hp l d e f accum (by
    intro x _
    unfold flux wt
    rw [←hatSquare hz x]
    exact cost_expansion)
  have i₀ : tent z 0=0 := by unfold tent; grind
  have i₁ : tent z n=0 := by unfold tent; grind
  rw [i₀,i₁] at y
  have v := gateTotal hc (by grind : 0 < 2*z) m
  change Y ≤ (I (wt g g) n-I (wt g g) 0)+s*(I (wt β (wt q q)) n-I (wt β (wt q q)) 0)+
    2*t*(s-r)*(I (wt β (wt q (tent z))) n-I (wt β (wt q (tent z))) 0)+
    t^2*(2*z+s*(I (wt β (wt (tent z) (tent z))) n-I (wt β (wt (tent z) (tent z))) 0))
  have a : I (gate (2*z)) n=2*z+I (gate (2*z)) 0 := by grind
  rw [a] at y
  grind

#print axioms testCost

end Short.RI
