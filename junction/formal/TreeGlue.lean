import TreeLeaf
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {d : Segment w₁ L₁ K₁} {e : Segment w₂ L₂ K₂}
variable {C S A B : R → R → R} {P T V W : R → Jet R}

theorem assemble (p : Solver d) (q : Solver e) (hr : 0 ≤ r)
    (z : Jump w b c r (p.model.X r).v (q.model.X r).v f g u v) :
    Tree w w₁ w₂ b c L₁ L₂ r 0 1 (u c) := by
  refine ⟨_,_,_,_,edge z.left,edge z.right,z.initial,z.join,rfl,?_,?_⟩
  · rw [z.slope,show r*(p.model.X r).v=r*p.model.rho r*1 by
      unfold Arm.X; dsimp only; grind]
    exact p.leaf hr 1
  rw [z.flux,show g b+r*(q.model.X r).v*f b-g b=r*(q.model.X r).v*f b by grind]
  exact q.leaf hr _

theorem convertMean (hr : 0 < r) (h : Tree w w₁ w₂ b c L₁ L₂ r 0 1 (1+r*m)) :
    Mean w w₁ w₂ b c L₁ L₂ r m := by
  have i := Field.inv_mul_cancel (a:=r) (by grind)
  have q := h.map (s:=-r⁻¹) (q:=r⁻¹) (e:=1) (by grind)
  rw [show -r⁻¹+r⁻¹*1=0 by grind,show -r⁻¹+r⁻¹*(1+r*m)=m by grind] at q
  exact q

theorem positiveMean (p : Solver d) (q : Solver e)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (a : Transfer 1 w C S) (i : Transfer c (fun t => w (b+t)) A B)
    (z : Matches b c C S B P T V W) (hr : 0 < r) :
    Mean w w₁ w₂ b c L₁ L₂ r (val (profile P T V W p.model.X q.model.X) r) := by
  obtain ⟨f,g,u,v,l,_⟩ := jumpExists a i hb hl unit (le_of_lt hr)
    (p.model.X r).v (q.model.X r).v
  have t := assemble p q (le_of_lt hr) l
  rw [z.target hc a i hb hl unit (le_of_lt hr) _ _ l] at t
  exact convertMean hr t

theorem identity (hc : CompleteUnit R) (hl : 0 < L) (a : Transfer L w C S)
    (ht : Inside L t) : C 0 t=1 ∧ S 0 t=t := by
  have p := a.pair hc hl
  have l := p.cos.equation 0 (le_refl _) _ ht
  have m := p.sin.equation 0 (le_refl _) _ ht
  unfold mono at l m
  rw [Semiring.pow_zero] at l
  rw [Semiring.pow_succ,Semiring.pow_zero] at m
  grind

theorem originValue (p : Solver d) (q : Solver e)
    (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (a : Transfer 1 w C S) (i : Transfer c (fun t => w (b+t)) A B)
    (z : Matches b c C S B P T V W) :
    val (profile P T V W p.model.X q.model.X) 0=I (I w) 1+d.mass+c*e.mass := by
  have t := (identity hc zero_lt_one a (endpoint zero_le_one)).2
  have x := (identity hc zero_lt_one a (t:=b) ⟨hb,by grind⟩).1
  have y := (identity hc hl i (endpoint (le_of_lt hl))).2
  obtain ⟨_,ts,tv,_⟩ := z.identify 0 (le_refl _)
  have u : (p.model.X 0).v=d.mass := p.atZero
  have v : (q.model.X 0).v=e.mass := q.atZero
  simp only [val,profile,YLow.mean,YLow.interval,junction,add,times,rate]
  rw [z.origin hc a,←ts,t,tv,x,y,u,v]
  grind

#print axioms positiveMean
#print axioms originValue
end Short.Phys
