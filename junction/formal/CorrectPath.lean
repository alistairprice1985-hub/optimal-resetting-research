import CorrectGrowth
import ShortUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {X : R → Jet R} {W φ : Jet R} {x ν : R}

theorem tangent (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r) (q : 0 ≤ p) :
    (X 0).d-p*(X 0).v ≤ (1+p*r)*(X r).d-p*(X r).v := by
  have h := (((Short.D.const 1).add ((Short.D.const p).mul Short.D.id)).mul f.twice).sub
    ((Short.D.const p).mul f.diff)
  have j := monotone hc h (le_refl _) l (by
    intro t i _
    have := mul_nonneg (show 0 ≤ 1+p*t by have := mul_nonneg q (le_of_lt i); grind)
      (f.signs t (le_of_lt i)).2.2
    grind)
  grind

theorem pathSupport (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r)
    (q : 0 ≤ p) (k : x*(1+p*r) ≤ p) (w : φ.d= -x*φ.v) (a : 0 ≤ φ.v) :
    φ.v*((X 0).d-p*(X 0).v) ≤ (1+p*r)*(times (X r) φ).d := by
  have := mul_le_mul_of_nonneg_left (tangent hc f l q) a
  have := mul_le_mul_of_nonneg_right k (mul_nonneg (f.signs r l).1 a)
  simp only [times,w]
  grind

theorem remainder (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r) :
    (X r).v ≤ (X 0).v+r*(X r).d := by
  have h := (Short.D.id.mul f.twice).sub f.diff
  have j := monotone hc h (le_refl _) l (by
    intro t i _
    have := mul_nonneg (le_of_lt i) (f.signs t (le_of_lt i)).2.2
    grind)
  grind

theorem floorPath (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r) :
    (X 0).v ≤ (X r).v :=
  monotone hc f.diff (le_refl _) l (fun t i _ => (f.signs t (le_of_lt i)).2.1)

theorem pairDD (w : φ.d= -x*φ.v) (j : 2*x^2*φ.v ≤ φ.dd) (t : 0 ≤ W.v) :
    W.dd*φ.v ≤ (times W φ).dd+2*x*(times W φ).d := by
  have := mul_le_mul_of_nonneg_left j t
  simp only [times,w]
  grind

theorem xrise (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r)
    (q : 0 ≤ p) (k : x*(1+p*r) ≤ p) (w : φ.d= -x*φ.v)
    (v : 0 < ν) (a : ν ≤ φ.v) (m : ν*(1+p*r)≤1)
    (j : 0 ≤ D) (h : D ≤ (X 0).d-p*(X 0).v) :
    ν^2*D ≤ (times (X r) φ).d := by
  have p0 := mul_nonneg q l
  have L := pathSupport hc f l q k w (show 0 ≤ φ.v by grind)
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ φ.v by grind)
  have := mul_le_mul_of_nonneg_right a j
  have := mul_le_mul_of_nonneg_right m (mul_nonneg (le_of_lt v) j)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 1+p*r by grind)).mp
  grind

theorem grise (hc : CompleteUnit R) (f : PathFactor X) (l : 0 ≤ r)
    (q : 0 ≤ p) (k : x*(1+p*r) ≤ p) (w : φ.d= -x*φ.v)
    (a : 0 ≤ φ.v) (m : φ.v≤1)
    (j : 0 ≤ h) (g : -h ≤ (X 0).d-p*(X 0).v) :
    -h ≤ (times (X r) φ).d := by
  have p0 := mul_nonneg q l
  have L := pathSupport hc f l q k w a
  have u := mul_le_mul_of_nonneg_left g a
  have := mul_le_mul_of_nonneg_right m j
  have := mul_nonneg p0 j
  apply (mul_le_mul_iff_of_pos_left (show 0 < 1+p*r by grind)).mp
  grind
#print axioms xrise
end Correct
