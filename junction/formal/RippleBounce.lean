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

theorem Small.ceiling : ∀ x,Inside L x → f x-ray E ξ x≤δ+ray E ξ L := by
  have h:=v.src.complete
  have p:=rayP h z₀.exp z₀.pos L
  have u':=mirrorP h z₀.exp z₀.pos L
  have a:=(((Pr.const h δ).plus p h).plus u' h).minus v.dF h
  have b:=(((Pr.const h 0).plus (p.scale h (-ξ)) h).plus (u'.scale h ξ) h).minus z₀.acc h
  have m:=le_of_lt v.src.len
  have n:=mul_pos z₀.pos z₀.pos
  have q : Arbor.Edge L (fun x=>δ+ray E ξ x+mirror E ξ L x-f x)
      (fun x=>0+ -ξ*ray E ξ x+ξ*mirror E ξ L x- -r*g x):=by
    refine ⟨m,a,_,_,b,n,?_⟩
    intro x i _
    have := mul_le_mul_of_nonneg_left (z₀.tilt i).1 (le_of_lt n)
    grind (ematch := 0)
  have l:=q.start h (by intro _;rw [v.gL,meet];grind)
  intro x i
  have b₀ : 0<mirror E ξ L 0:=z₀.exp.pos _
  have :=l.2 (by rw [rayAt z₀.exp,v.f0];have :=z₀.nn;grind) x i
  have :=mirrorBelow z₀.exp z₀.pos i
  grind

theorem Small.tight (i : Inside L x) :
    -(δ*δ+ray E ξ L)≤u x*(f x-ray E ξ x) ∧ u x*(f x-ray E ξ x)≤δ*δ+ray E ξ L := by
  have a:=z₀.fall x i
  have b:=z₀.ceiling x i
  have y : 0≤ray E ξ L:=le_of_lt (z₀.exp.pos _)
  have q:=mul_le_mul_of_nonneg_right (show δ≤1 by have :=z₀.cap;grind) y
  by_cases m : 0≤u x
  · have :=mul_le_mul_of_nonneg_left a m
    have :=mul_le_mul_of_nonneg_left b m
    have :=mul_le_mul_of_nonneg_right (z₀.box _ i).2 z₀.nn
    have :=mul_le_mul_of_nonneg_right (z₀.box _ i).2 y
    grind (ematch := 0)
  have n : 0≤ -u x:=by grind
  have :=mul_le_mul_of_nonneg_left a n
  have :=mul_le_mul_of_nonneg_left b n
  have :=mul_le_mul_of_nonneg_right (z₀.box _ i).1 z₀.nn
  have :=mul_le_mul_of_nonneg_right (z₀.box _ i).1 y
  grind (ematch := 0)
#print axioms Small.tight

end Ripple

