import RippleRay
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t x y z h l L B C D X Y K M ξ ρ δ P H : R} {i j k n m : Nat}
variable {f g F G U E w u W Z : R → R}
variable {v : Robust.Trace w L K r ρ f g}
structure Small (v : Robust.Trace w L K r ρ f g) (E u : R → R) (ξ B δ : R) : Prop where
  exp : Switch.BM.Exponential E
  pos : 0<ξ
  sq : ξ^2=B*r
  nn : 0≤δ
  cap : 16*δ≤1
  reg : Reg L u
  box : ∀ x, Inside L x → -δ≤u x ∧ u x≤δ
  den : ∀ x, Inside L x → w x=B*(1+u x)

variable (z₀ : Small v E u ξ B δ)
include z₀

theorem Small.acc : Pr L (fun x=> -r*g x) (fun x=>ξ^2*((1+u x)*f x)) := by
  have h:=v.src.complete
  have t:=v.dG.scale h (-r)
  have e (x) (l : Inside L x) : -r* -(w x*f x)=ξ^2*((1+u x)*f x) := by
    rw [z₀.den x l,z₀.sq]
    grind
  exact t.eq h (t.ok.agree (fun x l => (e x l).symm)) e

theorem Small.tilt (i : Inside L x) : -δ≤u x*f x ∧ u x*f x≤δ := by
  have t:=mul_le_mul_of_nonneg_left (v.cap i) z₀.nn
  have :=mul_le_mul_of_nonneg_right (z₀.box _ i).1 (v.ff x i)
  have :=mul_le_mul_of_nonneg_right (z₀.box _ i).2 (v.ff x i)
  grind

theorem Small.fall : ∀ x,Inside L x → -δ≤f x-ray E ξ x := by
  have h:=v.src.complete
  have p:=rayP h z₀.exp z₀.pos L
  have a:=((Pr.const h δ).plus v.dF h).minus p h
  have b:=((Pr.const h 0).plus z₀.acc h).minus (p.scale h (-ξ)) h
  have m:=le_of_lt v.src.len
  have n:=mul_pos z₀.pos z₀.pos
  have q : Arbor.Edge L (fun x=>δ+f x-ray E ξ x) (fun x=>0+ -r*g x- -ξ*ray E ξ x):=by
    refine ⟨m,a,_,_,b,n,?_⟩
    intro x i _
    have := mul_le_mul_of_nonneg_left (z₀.tilt i).2 (le_of_lt n)
    grind (ematch := 0)
  have l:=q.start h (by
    intro _
    rw [v.gL]
    have :=mul_pos z₀.pos (show 0<ray E ξ L from z₀.exp.pos _)
    grind)
  intro x i
  have :=l.2 (by rw [rayAt z₀.exp,v.f0];have :=z₀.nn;grind) x i
  grind
#print axioms Small.fall

end Ripple

