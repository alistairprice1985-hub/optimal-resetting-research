import CorrectRaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
namespace Raw
variable {A : Nat → R} {s : Segment w L K} {t : Segment v M K}
variable (f : PathParts b c k P X Y U W A) (m : Solver s) (n : Solver t)
include f
variable {h ν d D p B : R}
theorem shape (z : B=coeff b c k m) (eq : p=m.model.loss 0*m.model.mass⁻¹)
    (a : p-A 1=h) (hp : 0 < h) (vp : 0 < ν) (dp : 0 < d)
    (sz : ν*(1+p*r)≤1) (sl : D ≤ unit b c*((X 0).d-p*(X 0).v))
    (mn : d ≤ ν^2*D) (q : d ≤ ν*A 2) (sm : d+r*h+B*p ≤ ν^2) :
    Physical (T b c P X m) (G W m) (scale k⁻¹ Y) (shiftP b c P X m) (scale (unit b c) X)
      W (normalize m.model) B r h p ν d D := by
  have t := f.gives.factor (le_trans (show A 0 ≤ 1 by rw [f.one];exact le_refl _) f.slope)
  refine ⟨factorScale f.xp (le_of_lt (unitPos f)),t,
    factorScale f.yp (le_of_lt (inv_pos_iff.mpr f.kp)),fun _ l => pos f m l,?_,
    fun _ _ => rfl,fun _ _ => rfl,f.gives.at0.1.trans f.one,?_,?_,hp,vp,?_,dp,sz,?_,mn,?_,sm⟩
  · rw [eq]; exact regulated m
  · simp only [scale,times,fixed,f.y0]
    exact Field.inv_mul_cancel (by have := f.kp;grind)
  · rw [f.gives.at0.2];exact a
  · rw [z];exact mul_pos (loadPos f m) f.kp
  · simp only [scale,times,fixed];grind
  intro x l _
  have := mul_le_mul_of_nonneg_left (quad f l) (le_of_lt vp)
  grind

omit f in
theorem axis (l : 0 ≤ r) :
    (n.Z r).v>0 ∧ ((n.Z r).v)⁻¹=n.model.rho r := by
  have u := n.rhoPositive l
  change 0 < (n.model.rho r)⁻¹ ∧ ((n.model.rho r)⁻¹)⁻¹=n.model.rho r
  have i := inv_pos_iff.mpr u
  have a := Field.inv_mul_cancel (a:=(n.model.rho r)⁻¹) (by grind)
  have b := Field.inv_mul_cancel (a:=n.model.rho r) (by grind)
  exact ⟨i,le_antisymm (YLow.cancel i (by grind)) (YLow.cancel i (by grind))⟩
#print axioms shape
end Raw
end Correct
