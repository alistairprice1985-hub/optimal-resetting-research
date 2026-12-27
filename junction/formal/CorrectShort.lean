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
variable {X W φ P : R → Jet R} {ν : R}
structure ShortArm (φ : R → Jet R) (p : R) : Prop extends Response φ where
  mass : (φ 0).v=1
  moment : (φ 0).d= -p
  hp : 0 < p

namespace ShortArm
variable (j : ShortArm φ p)
include j

theorem slope (hc : CompleteUnit R) (l : 0 ≤ r) :
    0 ≤ p*(φ r).v+(1+p*r)*(φ r).d := by
  have der := ((Short.D.const p).mul j.diff).add
    (((Short.D.const 1).add ((Short.D.const p).mul Short.D.id)).mul j.twice)
  apply der.noDip hc (by rw [j.mass,j.moment]; grind) _ l
  intro x hx f
  have z := j.tail x hx
  have nn := z.nn
  have pp := j.hp
  have w := mul_nonneg (le_of_lt pp) hx
  have up := mul_nonneg (le_of_lt pp) nn
  have l : (φ x).d < 0 := by
    by_cases h : 0 ≤ (φ x).d
    · have := mul_nonneg (show 0 ≤ 1+p*x by grind) h
      grind
    grind
  have := mul_pos_of_neg_of_neg l f
  have := mul_le_mul_of_nonneg_left z.moment (show 0 ≤ 1+p*x by grind)
  have k : 0 < (φ x).v*(2*p*(φ x).d+(1+p*x)*(φ x).dd) := by grind
  by_cases h : 2*p*(φ x).d+(1+p*x)*(φ x).dd ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos nn h
    grind
  grind

theorem jensen (hc : CompleteUnit R) (l : 0 ≤ r) :
    1 ≤ (1+p*r)*(φ r).v ∧ (φ r).v ≤ 1 := by
  have v := ((Short.D.const 1).add ((Short.D.const p).mul Short.D.id)).mul j.diff
  have a := monotone hc v (le_refl _) l (by
    intro x h _
    have := j.slope hc (le_of_lt h)
    grind)
  have b := monotone hc ((Short.D.const 0).sub j.diff) (le_refl _) l (by
    intro x h _; have := (j.tail x (le_of_lt h)).dec; grind)
  have := j.mass
  grind

theorem bounds (hc : CompleteUnit R) (l : 0 ≤ r) (u : r ≤ b)
    (v : 0 < ν) (k : ν*(1+p*b)≤1) :
    ν ≤ (φ r).v ∧ (φ r).v ≤ 1 ∧
    ∃ x, 0 ≤ x ∧ x ≤ p ∧ ν ≤ 1-r*x ∧ (φ r).d= -x*(φ r).v ∧
      2*x^2*(φ r).v ≤ (φ r).dd ∧ x*(1+p*r) ≤ p := by
  have t := j.hp
  have a := mul_nonneg (le_of_lt t) l
  have g := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos v t))
  obtain ⟨z,e⟩ := j.jensen hc l
  have h : ν ≤ (φ r).v := (mul_le_mul_iff_of_pos_left (show 0 < 1+p*r by grind)).mp (by grind)
  have w := lt_of_lt_of_le v h
  let x := (-(φ r).d)/(φ r).v
  have f : (φ r).v*x= -(φ r).d := ratio w
  have c := j.tail r l
  have d : 0 ≤ x := (mul_le_mul_iff_of_pos_left w).mp (by rw [f]; have := c.dec; grind)
  have q : x*(1+p*r) ≤ p := by
    have := j.slope hc l
    apply (mul_le_mul_iff_of_pos_left w).mp
    rw [←Semiring.mul_assoc,f]
    grind
  have s := mul_nonneg d a
  refine ⟨h,e,x,d,by grind,?_,by grind,?_,q⟩
  · have := mul_le_mul_of_nonneg_left q l
    apply (mul_le_mul_iff_of_pos_left (show 0 < 1+p*r by grind)).mp
    grind
  apply (mul_le_mul_iff_of_pos_left w).mp
  have m := c.moment
  rw [show (φ r).d= -(φ r).v*x by grind] at m
  grind
#print axioms bounds
end ShortArm
end Correct
