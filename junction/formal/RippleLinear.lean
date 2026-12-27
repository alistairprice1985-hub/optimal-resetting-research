import RippleWronskian
import RippleBounce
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

theorem Small.reflectCap :
    0≤f L*ray E ξ L ∧ f L*ray E ξ L≤ray E ξ L:=by
  have l : Inside L L:=⟨le_of_lt v.src.len,le_refl _⟩
  have i : 0≤ray E ξ L:=le_of_lt (z₀.exp.pos _)
  have :=mul_le_mul_of_nonneg_right (v.cap l) i
  exact ⟨mul_nonneg (v.ff L l) i,by grind⟩

theorem Small.coarse (hm : r*ρ=ξ*H) : (1-δ)*(1-ray E ξ L)≤H := by
  have h:=v.src.complete
  have l : Inside L L:=⟨le_of_lt v.src.len,le_refl _⟩
  have p:=z₀.rayRegular
  have a : Reg L (fun x=>u x*f x*ray E ξ x):=(z₀.reg.mul (v.dF.reg h)).mul p
  have k:=(p.scale (-δ)).leI a h l (fun x t =>
    mul_le_mul_of_nonneg_right (z₀.tilt t).1 (le_of_lt (z₀.exp.pos _)))
  rw [p.scaleI h _ l] at k
  have :=mul_le_mul_of_nonneg_left k (le_of_lt z₀.pos)
  have :=congrArg (fun x=>δ*x) z₀.mass
  have :=z₀.reflectCap.2
  rw [z₀.formula hm]
  grind (ematch := 0)

theorem Small.weighted (g : R → R) (k : Reg L g) (d : 0≤D)
    (b : ∀ x,Inside L x → -D≤g x ∧ g x≤D) :
    -D≤ξ*I (fun x=>g x*ray E ξ x) L ∧ ξ*I (fun x=>g x*ray E ξ x) L≤D := by
  have h:=v.src.complete
  have l : Inside L L:=⟨le_of_lt v.src.len,le_refl _⟩
  have p:=z₀.rayRegular
  have c₀ : Reg L (fun x=>g x*ray E ξ x):=k.mul p
  have a:=(p.scale (-D)).leI c₀ h l (fun x t =>
    mul_le_mul_of_nonneg_right (b _ t).1 (le_of_lt (z₀.exp.pos _)))
  have c:=c₀.leI (p.scale D) h l (fun x t =>
    mul_le_mul_of_nonneg_right (b _ t).2 (le_of_lt (z₀.exp.pos _)))
  rw [p.scaleI h _ l] at a c
  have :=mul_le_mul_of_nonneg_left a (le_of_lt z₀.pos)
  have :=mul_le_mul_of_nonneg_left c (le_of_lt z₀.pos)
  have :=congrArg (fun x=>D*x) z₀.mass
  have :=mul_nonneg d (show 0≤ray E ξ L from le_of_lt (z₀.exp.pos _))
  grind (ematch := 0)
#print axioms Small.coarse
#print axioms Small.weighted

end Ripple

