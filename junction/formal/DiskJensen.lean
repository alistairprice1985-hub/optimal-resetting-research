import DiskTangent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F : Plane R} {u : Nat → R} {C : R}

theorem openRight (hz : 0 < Z) (l : rad Z x y < Z^2) : 0 < x := by
  have := sq_nonneg (a:=y)
  have := sq_nonneg (a:=x)
  unfold rad at l
  apply (mul_lt_mul_iff_of_pos_left hz).mp
  grind

theorem tilt_series (hz : 0 < Z) (h : Tangent F Z C)
    (q : Count.Band u n a Z) (p : 0 < a) (e : Interior F Z Z u n) :
    Deflated Z Z u n (tilt F Z C) := by
  apply e.weight hz (largeBand q p) ((regularRad Z Z 0).pow 13)
  · exact fun _ _ _ => Near.all (h.tilt_cont hz)
  intro i j k
  exact h.tilt_eq hz (openRight hz k) (by grind)

theorem centerPos (hz : 0 < Z) (h : Tangent F Z C) : 0 < tilt F Z C Z 0 := by
  rw [h.tilt_center hz]
  exact mul_pos h.anchor (Moments.power_pos hz 26)

theorem edgePay (hz : 0 < Z) (h : Tangent F Z C) (s : 2^14*C ≤ 2^p)
    (x y : R) (e : rad Z x y = Z^2) : tilt F Z C x y ≤ 2^p * tilt F Z C Z 0 :=
  le_trans (h.tilt_edge hz e) (mul_le_mul_of_nonneg_right s
    (by have := centerPos hz h; grind))

/-- Jensen's product at the tangent radius, without integrating any
    logarithms. The input exponent p pays for 2^14 times the relative
    squared-modulus constant. -/
theorem tangentJensen (hc : CompleteUnit R) (hz : 0 < Z)
    (q : Count.Band u n a Z) (ha : 0 < a)
    (h : Tangent F Z C) (e : Interior F Z Z u n)
    (s : 2^14*C ≤ 2^p) (pay : (p:R) ≤ A) :
    Count.Jensen u n Z A :=
  jensen hc hz q (tilt_series hz h q ha e) (centerPos hz h) pay (edgePay hz h s)

def HighWitness (u : Nat → R) (n : Nat) (Z A : R) :=
  ∃ (F : Plane R) (C : R) (p : Nat), Tangent F Z C ∧ Interior F Z Z u n ∧
    2^14*C ≤ 2^p ∧ (p:R) ≤ A

theorem HighWitness.bound (hc : CompleteUnit R) (hz : 0 < Z)
    (q : Count.Band u n a Z) (ha : 0 < a) (h : HighWitness u n Z A) :
    Count.Jensen u n Z A := by
  obtain ⟨F,C,p,l,e,s,b⟩ := h
  exact tangentJensen hc hz q ha l e s b

#print axioms tangentJensen

end DiskProof
