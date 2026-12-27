import CorrectGreen
import CorrectVariance
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Green Short.RI
variable {K L m t p q x w₀ : R} {w U V F : R → R}
namespace GreenArm
variable {s : Segment w L K} (d : Solver s)
theorem qUpper :
    d.model.energy 0*d.model.mass⁻¹ ≤ d.model.C^2 := by
  let a := d.model
  have i := a.next 0 (le_refl _) (a.g 0)
  have h := a.op (a.g 0)
  have j := a.b.quad (a.f 0) (a.g 0) a.C (-1)
  have l := mul_le_mul_of_nonneg_left (a.boundedF (r:=0) (le_refl _)) (sq_nonneg (a:=a.C))
  have cp : 0 < a.C := mul_pos s.len s.massPositive
  have q : a.energy 0 ≤ a.C^2*a.mass := by
    apply YLow.cancel cp
    unfold Arm.energy
    have eq : a.A (a.g 0) (a.g 0)=a.B (a.f 0) (a.g 0) := by grind
    rw [eq] at h
    grind
  apply (mul_le_mul_iff_of_pos_right (mp d)).mp
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := mp d;grind),Semiring.mul_one]
  exact q

theorem identity : d.model.energy 0=s.A (s.green one) (s.green one) := by
  have z : d.model.g 0=s.green one := by
    change d.get 0 (s.green (d.f 0))=_
    rw [d.initial,d.f0]
  have := d.model.next 0 (le_refl _) (d.model.g 0)
  unfold Arm.energy
  rw [z] at this ⊢
  change d.model.B _ _=d.model.A _ _
  grind

theorem qLower (a : d.model.loss 0*d.model.mass⁻¹=p)
    (b : d.model.energy 0*d.model.mass⁻¹=q) :
    d.model.mass^4 ≤ 45*K^2*(q-p^2) := by
  have pm := mp d
  have j : d.model.loss 0=s.B one one := by
    change s.B (d.f 0) (d.f 0)=_
    rw [d.f0]
  have x : d.model.loss 0=p*d.model.mass := by
    rw [←a,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have y : d.model.energy 0=q*d.model.mass := by
    rw [←b,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have l := variance s p
  rw [←identity d,←j,←d.atZero,x,y] at l
  apply YLow.cancel pm
  grind
#print axioms qLower
#print axioms qUpper
end GreenArm
end Correct
