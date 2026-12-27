import CorrectPaste
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
theorem factorScale (x : PathFactor X) (i : 0 ≤ k) : PathFactor (scale k X) := by
  refine ⟨scaleC _ x.toCurve,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left x.atZero i
    simp only [scale,times,fixed];grind
  intro r l
  obtain ⟨a,b,c⟩ := x.signs _ l
  have := mul_nonneg i a
  have := mul_nonneg i b
  have := mul_nonneg i c
  simp only [scale,times,fixed];grind

structure PathParts (b c k : R) (P X Y U W : R → Jet R) (A : Nat → R) : Prop where
  bp : 0<b
  cp : 0<c
  kp : 0<k
  pp : PathMean P
  xp : PathFactor X
  yp : PathFactor Y
  y0 : (Y 0).v=k
  norm : ∀ r, 0≤r → (U r).v=b*c*(W r).v
  power : Entire A
  gives : Realizes A W
  one : A 0=1
  slope : 1≤12*A 1

def raw (P X Y U A B : R → Jet R) := val (profile P X Y U A B)

namespace Raw
variable {A : Nat → R} {s : Segment w L K} {t : Segment v M K}
variable (f : PathParts b c k P X Y U W A) (m : Solver s) (n : Solver t)

def unit (b c : R) := (b*c)⁻¹
noncomputable def coeff (b c k : R) (m : Solver s) := unit b c*m.model.mass⁻¹*k
noncomputable def load (b c : R) (m : Solver s) := unit b c*m.model.mass⁻¹
noncomputable def shiftP (b c : R) (P X : R → Jet R) (m : Solver s) := fun r =>
  YLow.add (scale (load b c m) P r)
    (fixed (-(load b c m*(P 0).v+unit b c*(X 0).v)) r)
noncomputable def T (b c : R) (P X : R → Jet R) (m : Solver s) := fun r =>
  YLow.add (shiftP b c P X m r) (times (scale (unit b c) X r) (normalize m.model r))
noncomputable def G (W : R → Jet R) (m : Solver s) :=
  fun r => times (W r) (normalize m.model r)
include f
theorem unitPos : 0 < unit b c := inv_pos_iff.mpr (mul_pos f.bp f.cp)
theorem loadPos : 0 < load b c m := mul_pos (unitPos f) (inv_pos_iff.mpr (mp m))
theorem tc : Curve (T b c P X m) :=
  ((scaleC _ f.pp.toCurve).add (fixedC _)).add ((scaleC _ f.xp.toCurve).mul (regulated m).toCurve)
theorem gc : Curve (G W m) := f.gives.curve.mul (regulated m).toCurve

theorem zero : (T b c P X m 0).v=0 := by
  have q := (regulated m).mass
  simp only [T,shiftP,fixed,scale,times,YLow.add,q]
  grind

theorem pos (l : 0 ≤ r) :
    0 ≤ (shiftP b c P X m r).d ∧ 0 ≤ (shiftP b c P X m r).dd := by
  have a := le_of_lt (loadPos f m)
  obtain ⟨x,y⟩ := f.pp.pos _ l
  have := mul_nonneg a x
  have := mul_nonneg a (le_of_lt y)
  simp only [shiftP,fixed,scale,times,YLow.add]
  grind

theorem quad (l : 0 ≤ r) : 2*A 2 ≤ (W r).dd := by
  have a := f.gives.second.low l
  simp only [delta,Semiring.natCast_succ,Semiring.natCast_zero] at a
  grind
#print axioms quad
end Raw
end Correct
