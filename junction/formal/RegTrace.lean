import RegLinear
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

theorem Reg.linI (p : Reg L f) (q : Reg L g) (hc : CompleteUnit R) (t : R)
    (hx : Inside L x) : I (fun z => f z+t*g z) x=I f x+t*I g x :=
  (regOp hc L).linear (t:=t) (f:=fun z => f z+t*g z) (g:=f) (h:=g)
    (p.add (q.scale _)) p q (fun _ _ => rfl) x hx

theorem Reg.equalI (p : Reg L f) (q : Reg L g) (hc : CompleteUnit R) (hx : Inside L x)
    (l : ∀ z, Inside L z → f z=g z) : I f x=I g x := by
  have a := (regOp hc L).linear (f:=f) (g:=g) (h:=g) (t:=0) p q q (by
    intro z hz
    rw [l z hz]
    grind) x hx
  change I f x=I g x+0*I g x at a
  grind

theorem Reg.addI (p : Reg L f) (q : Reg L g) (hc : CompleteUnit R)
    (hx : Inside L x) : I (fun z => f z+g z) x=I f x+I g x := by
  have a := p.linI q hc 1 hx
  simp only [Semiring.one_mul] at a
  exact a

theorem Reg.subI (p : Reg L f) (q : Reg L g) (hc : CompleteUnit R)
    (hx : Inside L x) : I (fun z => f z-g z) x=I f x-I g x := by
  rw [show (fun z => f z-g z)=(fun z => f z+(-1)*g z) by funext z; grind,
    p.linI q hc _ hx]
  grind

theorem Reg.scaleI (p : Reg L f) (hc : CompleteUnit R) (t : R)
    (hx : Inside L x) : I (fun z => t*f z) x=t*I f x := by
  have a := (ofBV (zeroBV L)).linI p hc t hx
  rw [show (fun z => 0+t*f z)=(fun z => t*f z) by funext z; grind,zeroPrim hc hx] at a
  grind

theorem Reg.leI (p : Reg L f) (q : Reg L g) (hc : CompleteUnit R) (hx : Inside L x)
    (l : Below L f g) : I f x ≤ I g x := by
  have d := Reg.estimate (t:=0) hc p q (ofBV (zeroBV L)) (by
    intro y hy
    have := l y hy
    unfold lin
    grind) x hx
  unfold lin at d
  grind

/-- A primitive on the closed physical interval. -/
structure Pr (L : R) (F f : R → R) : Prop where
  ok : Reg L f
  eqn : ∀ x, Inside L x → F x=F 0+I f x

theorem Pr.primitive (p : Reg L f) (hc : CompleteUnit R) : Pr L (I f) f := by
  refine ⟨p,?_⟩
  intro x hx
  rw [p.zero hc (le_trans hx.1 hx.2)]
  grind

theorem Pr.const (hc : CompleteUnit R) (c : R) : Pr L (fun _ => c) (fun _ => 0) := by
  refine ⟨ofBV (zeroBV L),?_⟩
  intro x hx
  rw [zeroPrim hc hx]
  grind

theorem Pr.increment (p : Pr L F f) (hc : CompleteUnit R)
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (h : ∀ t, a ≤ t → t ≤ b → x ≤ f t ∧ f t ≤ y) :
    (b-a)*x ≤ F b-F a ∧ F b-F a ≤ (b-a)*y := by
  have i : Inside L a := ⟨ha,le_trans ab hb⟩
  have j : Inside L b := ⟨le_trans ha ab,hb⟩
  have := interval (p.ok.integral hc i) (p.ok.integral hc j) ha ab h
  rw [p.eqn b j,p.eqn a i]
  grind

theorem Pr.bv (p : Pr L F f) (hc : CompleteUnit R) : BV L F := by
  obtain ⟨K,_,q⟩ := p.ok.bound
  refine ⟨fun x => K*x,?_⟩
  intro a b l h u
  have := p.increment hc l h u (fun z i j => q z ⟨le_trans l i,le_trans j u⟩)
  grind

#print axioms Pr.bv
end Short.RI
