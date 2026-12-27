import RegEnergy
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

theorem variation (hc : CompleteUnit R) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hp : ∀ t, Inside n t → 0 ≤ β t) (p : Flow n β r Z g q)
    (trial : Pr n v (fun x => -u x)) (i : v 0=1) (j : v n=0)
    (a : Pr n F f)
    (h : ∀ x, Inside n x → f x=u x*u x+r*(β x*(v x*v x))) : Z ≤ F n-F 0 := by
  have w := ((p.two.product p.one hc).minus ((p.two.product trial hc).scale hc 2) hc).compare
    a hc (le_refl _) hn (le_refl _) (by
      intro t l m
      have := mul_nonneg (mul_nonneg hr (hp t ⟨l,m⟩)) (sq_nonneg (a:=v t-q t))
      have := sq_nonneg (a:=u t-g t)
      unfold flux
      rw [h t ⟨l,m⟩]
      grind)
  rw [p.unit,p.left,p.finish,i,j] at w
  grind

theorem major (hc : CompleteUnit R) (hn : 0 ≤ n) (hs : 0 ≤ s)
    (b : Reg n β) (hp : ∀ t, Inside n t → 0 ≤ β t) (p : Flow n β r Z g q)
    {Y : R} (l : Flow n β s Y u v) :
    Y ≤ (dar hc n).mass g+s*(dar hc n).potential β q := by
  have a := Pr.primitive ((p.gOK hc).mul (p.gOK hc)) hc
  have t := Pr.primitive (b.mul ((p.qOK hc).mul (p.qOK hc))) hc
  have y := variation hc hn hs hp l p.one p.unit p.finish (a.plus (t.scale hc s) hc)
    (by intro i _; rfl)
  change Y ≤ I (wt g g) n-I (wt g g) 0+s*(I (wt β (wt q q)) n-I (wt β (wt q q)) 0)
  grind

theorem tentTrial (hc : CompleteUnit R) (p : Flow n β r Z g q)
    (hz : 0 < z) (m : 2*z ≤ n) (t : R) :
    let H := fun x => q x+t*tent z x
    Pr n H (fun x => -(g x-t*hatGrad z x)) ∧ H 0=1 ∧ H n=0 := by
  have y := p.one.plus ((hatPr hc hz n).scale hc t) hc
  refine ⟨?_,?_,?_⟩
  · rw [show (fun x => -(g x-t*hatGrad z x))=(fun x => -g x+t*hatGrad z x) by
      funext a; grind]
    exact y
  · simp only [p.unit]; unfold tent; split <;> grind
  simp only [p.finish,show tent z n=0 by unfold tent; grind]; grind

theorem gateTotal (hc : CompleteUnit R) (hz : 0 < z) (m : z ≤ n) :
    I (gate z) n-I (gate z) 0=z := by
  have p := clip (L:=n) hc (le_of_lt hz)
  have q := p.eqn n (endpoint (le_trans (le_of_lt hz) m))
  rw [(gate_reg z n).zero hc (by grind)]
  unfold Cr.low at q
  split at q <;> split at q <;> grind

#print axioms variation
#print axioms major

end Short.RI
