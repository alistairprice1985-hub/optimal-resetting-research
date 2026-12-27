import RippleSmall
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
variable (z₀ : Small v E u ξ B δ)
include z₀

theorem Small.rayRegular : Reg L (ray E ξ) :=
  (rayP v.src.complete z₀.exp z₀.pos L).reg v.src.complete

theorem Small.mass : ξ*I (ray E ξ) L=1-ray E ξ L := by
  have h:=v.src.complete
  have p:=rayP h z₀.exp z₀.pos L
  have l : Inside L L:=⟨le_of_lt v.src.len,le_refl _⟩
  have t:=p.eqn L l
  rw [rayAt z₀.exp,z₀.rayRegular.scaleI h _ l] at t
  grind

theorem Small.formula (hm : r*ρ=ξ*H) :
    H=1-f L*ray E ξ L+ξ*I (fun x=>u x*f x*ray E ξ x) L := by
  have h:=v.src.complete
  have p:=rayP h z₀.exp z₀.pos L
  have m:=((v.dG.scale h r).minus (v.dF.scale h ξ) h).product p h
  have a : Reg L (fun x=>u x*f x*ray E ξ x):=(z₀.reg.mul (v.dF.reg h)).mul z₀.rayRegular
  have b:=m.eq h (a.scale (-(ξ^2))) (by
    intro x i
    dsimp only [flux]
    rw [z₀.den _ i]
    have := congrArg (fun t=>t*((1+u x)*f x*ray E ξ x)) z₀.sq
    dsimp only at this
    grind)
  have l : Inside L L:=⟨le_of_lt v.src.len,le_refl _⟩
  have t:=b.eqn L l
  rw [rayAt z₀.exp,v.gL,v.g0,v.f0,hm,a.scaleI h _ l] at t
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left z₀.pos).mp <;>
  grind (ematch := 0)
#print axioms Small.formula

end Ripple

