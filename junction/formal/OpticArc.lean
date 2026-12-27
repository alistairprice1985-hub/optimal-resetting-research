import OpticAnchor
import OpticProfile
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
variable {q : R}
def curve (a q : R) := -4*a*q
theorem Anchor.endState (p : Anchor a q l b) (m : -1≤512*(t*q) ∧ 512*(t*q)≤1)
    (h : 1≤t) :
    Anchor (a*t⁻¹) (t*q) (Optical.slope l (curve a q) (dist a q t))
      (reciprocal l b (curve a q) (dist a q t)) := by
  unfold Optical.slope reciprocal curve
  rw [show l+(-4*a*q)*dist a q t=l-4*a*q*dist a q t by grind,
    show b+2*l*dist a q t+(-4*a*q)*dist a q t^2=b+dist a q t*(l+(l-4*a*q*dist a q t)) by grind]
  exact p.step m h
theorem Anchor.profile (p : Anchor a q l b) (hc : CompleteUnit R)
    (m : -1≤512*(t*q) ∧ 512*(t*q)≤1) (h : 1≤t) :
    Profile (dist a q t) (fun x => (reciprocal l b (curve a q) x)⁻¹)
      (Optical.slope l (curve a q)) (reciprocal l b (curve a q)) := by
  have d : 0≤dist a q t := by
    have := p.small
    have j : 0<2*a*(1+q)*(1+t*q) := mul_pos (mul_pos (by have := p.pos;grind) (by grind)) (by grind)
    apply (mul_le_mul_iff_of_pos_right j).mp
    rw [dist,Semiring.zero_mul,Semiring.mul_assoc (a:=t-1),Field.inv_mul_cancel (by grind)];grind
  exact recProfile hc p.lp (p.endState m h).lp p.bp d p.invariant
#print axioms Anchor.profile
end Optical
