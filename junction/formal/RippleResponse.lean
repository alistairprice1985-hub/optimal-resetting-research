import RippleLinear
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

theorem accurate (z₀ : Small v E u ξ B δ) (hm : r*ρ=ξ*H)
    (pm : P=ξ*I (fun x=>u x*E (-(2*ξ*x))) L) :
    1+P-δ^2-2*E (-(ξ*L))≤H ∧ H≤1+P+δ^2+E (-(ξ*L)) := by
  have h:=v.src.complete
  have p:=z₀.rayRegular
  have a : Reg L (fun x=>u x*f x*ray E ξ x):=(z₀.reg.mul (v.dF.reg h)).mul p
  have b : Reg L (fun x=>u x*E (-(2*ξ*x))):=by
    refine (z₀.reg.mul (p.mul p)).agree ?_
    intro x _
    unfold wt ray
    rw [←z₀.exp.add,show -(ξ*x)+ -(ξ*x)= -(2*ξ*x) by grind]
  have k : Reg L (fun x=>u x*(f x-ray E ξ x)):=z₀.reg.mul ((v.dF.reg h).sub p)
  have i : 0≤δ*δ+ray E ξ L:=by
    have :=sq_nonneg (a:=δ)
    have : 0<ray E ξ L:=z₀.exp.pos _
    grind
  have q:=z₀.weighted _ k i (fun _ j => z₀.tight j)
  have e : (fun x=>u x*(f x-ray E ξ x)*ray E ξ x)=
      (fun x=>u x*f x*ray E ξ x-u x*E (-(2*ξ*x))) := by
    funext x
    unfold ray
    rw [show -(2*ξ*x)= -(ξ*x)+ -(ξ*x) by grind,z₀.exp.add]
    grind
  rw [e,a.subI b h ⟨le_of_lt v.src.len,le_refl _⟩] at q
  have :=z₀.reflectCap
  rw [z₀.formula hm,pm]
  unfold ray at *
  grind (ematch := 0)

theorem response (e₀ : Switch.BM.Exponential E)
    (v : Robust.Trace w L K r ρ f g) (xp : 0<ξ) (_bp : 0<B) (sq : ξ^2=B*r)
    (nn : 0≤δ) (cap : 16*δ≤1) (reg : Reg L u)
    (box : ∀ x, Inside L x → -δ≤u x ∧ u x≤δ) (eq : ∀ x, Inside L x → w x=B*(1+u x))
    (hm : r*ρ=ξ*H) (pm : P=ξ*I (fun x=>u x*E (-(2*ξ*x))) L) :
    (1-δ)*(1-E (-(ξ*L)))≤H ∧ 1+P-8*δ^2-2*E (-(ξ*L))≤H ∧ H≤1+P+8*δ^2+2*E (-(ξ*L)) := by
  have z₀ : Small v E u ξ B δ:=⟨e₀,xp,sq,nn,cap,reg,box,eq⟩
  refine ⟨z₀.coarse hm,?_⟩
  have :=accurate z₀ hm pm
  have :=e₀.pos (-(ξ*L))
  have :=sq_nonneg (a:=δ)
  grind (ematch := 0)
#print axioms accurate
#print axioms response

end Ripple

