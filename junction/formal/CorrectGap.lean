import CorrectCase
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
theorem start (u : PathFactor U) :
    (U 0).v=b*c ∧ (U 0).d=b*c*A 1 := by
  have j := Short.Angle.atOrigin u.toCurve (scaleC (b*c) f.gives.curve) f.norm
  simp only [scale,fixed,times,f.gives.at0.1,f.gives.at0.2,f.one] at j
  grind

omit f in
theorem opposite {g : R → R} {a r : R} (x : CoMin g a r) (z : UniqueWell g) : False := by
  obtain ⟨i,j,e,h⟩ := x
  obtain ⟨t,_,_,l⟩ := z
  have v := (l r).mp ⟨le_trans i (le_of_lt j),1,zero_lt_one,fun x l _ _ => h x l⟩
  have w := (l a).mp ⟨i,1,zero_lt_one,fun x l _ _ => by rw [e];exact h x l⟩
  grind

omit f in
theorem slopeSupport {p : R} (i : 0 < p) (h : p*(X 0).v ≤ (X 0).d) :
    Short.Angle.Supports p⁻¹ X := by
  unfold Short.Angle.Supports
  apply YLow.cancel i
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (nz i),Semiring.one_mul]
  exact h

theorem gap {a : R} (hc : CompleteUnit R) (w : PathFactor U)
    (x : A 1*(X 0).v ≤ (X 0).d) (y : A 1*(Y 0).v ≤ (Y 0).d)
    (h : CoMin (raw P X Y U m.model.X n.model.X) a r) :
    A 1 < m.model.loss 0*m.model.mass⁻¹ := by
  have i : 0 < A 1 := by have := f.slope;grind
  by_cases k : A 1 < m.model.loss 0*m.model.mass⁻¹
  · exact k
  have j : A 1*(U 0).v ≤ (U 0).d := by rw [(start f w).1,(start f w).2];grind
  have v (x : R) (l : 0 ≤ x) : 0 < (Y x).v :=
    lt_of_lt_of_le (show 0 < (Y 0).v by rw [f.y0];exact f.kp)
      (monotone hc f.yp.diff (le_refl _) l (fun t a _ => (f.yp.signs _ (le_of_lt a)).2.1))
  have z := mp m
  have low : 0 ≤ (m.model.X 0).v+(A 1)⁻¹*(m.model.X 0).d := by
    change 0 ≤ m.model.mass+(A 1)⁻¹*(-m.model.loss 0)
    have b := mul_le_mul_of_nonneg_right (show m.model.loss 0*m.model.mass⁻¹ ≤ A 1 by grind)
        (le_of_lt z)
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (nz z),Semiring.mul_one] at b
    apply YLow.cancel i
    have e : A 1*((A 1)⁻¹*(-m.model.loss 0))= -m.model.loss 0 := by rw [←Semiring.mul_assoc,Field.mul_inv_cancel (nz i),Semiring.one_mul]
    grind
  exact False.elim (opposite h (Short.Angle.criterion hc (le_of_lt (inv_pos_iff.mpr i)) f.pp
    f.xp f.yp w v (slopeSupport i x) (slopeSupport i y) (slopeSupport i j)
    m.model.response n.model.response low).1)
#print axioms gap
end Raw
end Correct
