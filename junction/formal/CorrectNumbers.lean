import CorrectRace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Reference
variable {ξ δ H b B D g y α x Q c : R}
theorem numbers (hp : 0<ξ) (d : 6*D=1) (z : 320*g=1) (w : ξ*B=16)
    (h : 8*H=3*δ) :
    (16*ξ<3645*δ^4 → 16*D^2*g<B*H^4) ∧ (64*ξ<10935*δ^4 → 64*D^2*g<3*B*H^4) := by
  have l : 11520*(D^2*g)=1 := by
    rw [show 11520*(D^2*g)=(6*D)^2*(320*g) by grind,d,z];grind
  have h4 := congrArg (fun x => x^4) h
  dsimp only at h4
  have t := congrArg (fun x => ξ*x) l
  dsimp only at t
  have hh : 4096*H^4=81*δ^4 := by grind
  have tt : 11520*(ξ*(D^2*g))=ξ := by grind
  constructor
  · intro m
    apply (mul_lt_mul_iff_of_pos_left hp).mp
    rw [show ξ*(B*H^4)=ξ*B*H^4 by grind,w]
    apply (mul_lt_mul_iff_of_pos_left (show (0:R)<11520 by grind)).mp
    rw [show 11520*(ξ*(16*D^2*g))=16*(11520*(ξ*(D^2*g))) by grind,tt,show 11520*(16*H^4)=45*(4096*H^4) by grind,hh]
    grind
  intro m
  apply (mul_lt_mul_iff_of_pos_left hp).mp
  rw [show ξ*(3*B*H^4)=3*(ξ*B)*H^4 by grind,w]
  apply (mul_lt_mul_iff_of_pos_left (show (0:R)<11520 by grind)).mp
  rw [show 11520*(ξ*(64*D^2*g))=64*(11520*(ξ*(D^2*g))) by grind,tt,show 11520*(3*16*H^4)=135*(4096*H^4) by grind,hh]
  grind

theorem constants (bb : 2*b=1) (ya : 12*y=1) (a : 12*α=1) (r : 360*c=1)
    (s : ξ^2=2) (i : 12*x=ξ) (q : 45*(Q-α^2)=(3*x)^4) :
    6*(Raw.unit b b*(y-α*b))=1 ∧
    320*(Q-α^2+c)=1 ∧ ξ*(Raw.unit b b*(3*x)⁻¹*1)=16 := by
  have u : Raw.unit b b=4 := by
    have h : 4*(b*b)=1 := by rw [show 4*(b*b)=(2*b)^2 by grind,bb];grind
    have j : 0<b*b := by grind
    have v := Field.mul_inv_cancel (a:=b*b) (by grind)
    unfold Raw.unit
    exact le_antisymm (YLow.cancel j (by grind)) (YLow.cancel j (by grind))
  have t : (12*α)*(2*b)=1 := by rw [a,bb];grind
  have z : 64*(3*x)^4=1 := by
    have h : (12*x)^4=4 := by rw [i,show ξ^4=(ξ^2)^2 by grind,s];grind
    grind
  rw [u]
  refine ⟨by grind,by grind,?_⟩
  have p : 3*x≠0 := by intro h;rw [h] at z;grind
  rw [←i,show 12*x*(4*(3*x)⁻¹*1)=16*((3*x)*(3*x)⁻¹) by grind,Field.mul_inv_cancel p]
  grind
#print axioms constants
#print axioms numbers
end Reference
end Correct
