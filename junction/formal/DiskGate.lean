import DiskDiameter
import DiskGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {F G : Plane R} {C : R} {u : Nat → R}

theorem gate (hc : CompleteUnit R) (ht : 0 < t) (h : 4*t ≤ Z) (hr : 2*r=t)
    (tan : Tangent F Z C) (cost : 2^14*C ≤ 2^p)
    (above : Count.Band u k r Z) (outer : Interior F Z Z u k) :
    (k:R)*t ≤ 6*((p:R)+1)*Z ∧
    ∃ (n : Nat) (a : R), (n:R)*t ≤ (2*(p:R)+2)*Z ∧ r ≤ a ∧ a ≤ 3*r ∧
      F Z 0 < F a 0 * 2^(6*(7*n+p)) := by
  have hz : 0 < Z := by grind
  have pr : 0 < r := by grind
  obtain ⟨n,l,g⟩ := crossing hc p ht h
  have reg := tilt_reg hz tan pr above outer
  obtain ⟨a,b,c,e⟩ := diameter hc ht h hr reg (centerPos hz tan) (edgePay hz tan cost) l
  constructor
  · have pp := Moments.cast_nn (R:=R) p
    have je := tangentJensen hc hz above pr tan outer cost (show (p:R) ≤ (p:R)+1 by grind)
    have hi := Count.high pr (by grind) above (by grind) je
    have op := Count.sum_mono (n:=k) (x:=fun _ => r) (y:=u) (fun i w => (above i w).1)
    rw [constSum] at op
    rw [←hr]
    grind
  refine ⟨n,a,g,b,c,?_⟩
  have pa : 0 < a := by grind
  have v := Count.product (le_of_lt pa) (le_of_lt pa)
    (show a ≤ Z by grind) (show a ≤ Z by grind)
  have k₀ := mul_le_mul_of_nonneg_right (show a ≤ Z by grind) (le_of_lt pa)
  have := square pa
  have j : rad Z a 0 ≤ Z^2 := by unfold rad; grind
  have d : rad 0 a 0 ≤ Z^2 := by unfold rad; grind
  have f := mul_le_mul_of_nonneg_left (powWeak (radNN _ _ _) d 13) (tan.nn a 0 pa)
  have w := mul_le_mul_of_nonneg_right f (High.pow_nn (show (0:R) ≤ 2 by grind) (6*(7*n+p)))
  rw [tan.tilt_center hz,tan.tilt_eq hz pa j] at e
  unfold weighted at e
  apply (mul_lt_mul_iff_of_pos_right (Moments.power_pos hz 26)).mp
  grind

#print axioms gate

end DiskProof
