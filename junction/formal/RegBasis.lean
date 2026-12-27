import RegEdge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {C S : R → R → R} {σ : Density L w} {hc : CompleteUnit R}
theorem Pr.affine (hc : CompleteUnit R) (L a b : R) :
    Pr L (fun t => a+b*t) (fun _ => b) := by
  refine ⟨regularC b,?_⟩
  intro t ht
  have p := Pr.primitive (regularC (L:=L) b) hc
  have z := p.increment (x:=b) (y:=b) hc (le_refl _) ht.1 ht.2
    (fun _ _ _ => ⟨le_refl _,le_refl _⟩)
  have j := p.ok.zero hc (le_trans ht.1 ht.2)
  grind

theorem Pr.change (p : Pr L F f) (h : ∀ x, Inside L x → G x=F x) : Pr L G f := by
  refine ⟨p.ok,?_⟩
  intro t ht
  rw [h t ht,h 0 ⟨le_refl _,le_trans ht.1 ht.2⟩,p.eqn _ ht]

theorem basis (hl : 0 ≤ L) (p : Solves (kernel hc σ).op f C)
    (i : ∀ x, f x=a+b*x) (hr : 0 ≤ r) :
    ∃ g, Edge w L r 0 (C r) g ∧ C r 0=a ∧ g 0=b := by
  have y : Reg L (C r) := p.test r hr
  have q := σ.variation.mul y
  have m := Pr.primitive q hc
  have k := Pr.primitive (m.reg hc) hc
  have v (x : R) (hx : Inside L x) :
      C r x=a+b*x+r*I (I (wt w (C r))) x := by
    rw [p.equation _ hr x hx,i]
    rfl
  refine ⟨_,⟨hc,((Pr.affine hc L a b).plus (k.scale hc r) hc).change v,
    _,(Pr.const hc b).plus (m.scale hc r) hc,?_⟩,?_,?_⟩
  · intro t _
    unfold wt
    grind
  · rw [v _ ⟨le_refl _,hl⟩,(m.reg hc).zero hc hl]; grind
  · rw [q.zero hc hl]; grind

theorem frame (hl : 0 ≤ L) (p : Pair (kernel hc σ) C S) (hr : 0 ≤ r) :
    ∃ u v, Edge w L r 0 (C r) u ∧ Edge w L r 0 (S r) v ∧
      C r 0=1 ∧ S r 0=0 ∧ u 0=0 ∧ v 0=1 := by
  obtain ⟨u,h,i,j⟩ := basis (a:=1) (b:=0) hl p.cos (by
    intro t; unfold mono; rw [Semiring.pow_zero]; grind) hr
  obtain ⟨v,d,e,f⟩ := basis (a:=0) (b:=1) hl p.sin (by
    intro t; unfold mono; rw [Semiring.pow_succ,Semiring.pow_zero]; grind) hr
  exact ⟨u,v,h,d,i,e,j,f⟩

theorem Edge.vanish (s : Density L w) (hr : 0 ≤ r) (p : Edge w L r 0 f g)
    (l : f 0=0) (m : g 0=0) (hx : Inside L x) : f x=0 ∧ g x=0 := by
  have z := le_trans hx.1 hx.2
  obtain ⟨C,S,a⟩ := regPair p.complete z s
  obtain ⟨u,v,d,e,i,j,k,n⟩ := frame z a hr
  have := d.wronskian e hx
  have := p.wronskian d hx
  have := p.wronskian e hx
  grind

#print axioms frame
#print axioms Edge.vanish

end Short.RI
