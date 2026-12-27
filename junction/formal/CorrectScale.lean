import CorrectGeometry
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem Tree.dimension (f : Tree R) : f.K*f.L^2=f.scaled^2 := by
  rw [f.length,show f.K*(f.e^4*f.scaled)^2=f.K*f.e^8*f.scaled^2 by grind,f.contrast]
  grind
theorem Tree.scales (f : Tree R) (hc : CompleteUnit R) : 2<9*f.K*f.L^2 := by
  obtain ⟨a⟩ := f.view hc
  have := a.split
  have := sq_nonneg (a:=2*f.b-1)
  have := a.gap hc
  have := a.momentBound
  have := sq_nonneg (a:=4*a.ell-3*f.scaled)
  rw [show 9*f.K*f.L^2=9*(f.K*f.L^2) by grind,f.dimension]
  grind
theorem Tree.excess (f : Tree R) (hc : CompleteUnit R) {d : R}
    (h : 9*f.K*f.L^2=2+9*f.e*d) : 0<d := by
  have := f.scales hc
  apply (mul_lt_mul_iff_of_pos_left f.ep).mp
  grind
#print axioms Tree.scales
end Correct
