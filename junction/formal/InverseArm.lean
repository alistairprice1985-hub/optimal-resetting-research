import InverseArmTent
import InverseArmScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}

namespace Data
variable (h : Data l β g q Z K r)
include h

theorem intercept (c : Curve Z) :
    0 < inertia Z r ∧ r ≤ 4*K*(inertia Z r)^2 ∧
      ∀ v, 0 ≤ v → K*v^2 ≤ r → v ≤ 2*inertia Z r := by
  rw [h.exactI c]
  exact ⟨h.mp,h.rateBound,fun _ vp vk => h.geometric vp vk⟩

theorem curvature (hc : CompleteUnit R) (c : Curve Z) (rp : 0 < r) :
    1 ≤ 2112*(-(Z r).dd)*K^2*(inertia Z r)^3 := by
  let z := (8*l.mass g)⁻¹
  have zp : 0 < z := inv_pos_iff.mpr (by have := h.mp; grind)
  have cut : 8*z*l.mass g=1 := by
    have := Field.inv_mul_cancel (show 8*l.mass g ≠ 0 by have := h.mp; grind)
    unfold z; grind
  rw [h.exactI c]
  have b := h.weightBound zp cut
  exact curvatureAlgebra h.mp h.cap zp cut (h.areaBound zp cut) h.rateBound h.rate
    (h.loadBound zp cut) b.1 b.2 (h.testBound hc c rp zp cut)

theorem strict (hc : CompleteUnit R) (c : Curve Z) (rp : 0 < r) : (Z r).dd < 0 := by
  have h1 := h.curvature hc c rp
  have h2 := (h.intercept c).1
  by_cases d : (Z r).dd < 0
  · exact d
  have n1 := mul_nonneg (mul_nonneg (le_of_lt h.cap) (le_of_lt h.cap))
    (mul_nonneg (mul_nonneg (le_of_lt h2) (le_of_lt h2)) (le_of_lt h2))
  have := mul_nonneg (show 0 ≤ (Z r).dd by grind) n1
  grind

#print axioms intercept
#print axioms curvature
#print axioms strict
end Data
end InverseArm
