import DiskRing
import DiskHole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F : Plane R} {u : Nat → R} {C : R}

theorem Num.reg (Z r : R) (u : Nat → R) (n : Nat) : Regular Z r (Num r u n) := by
  induction n with
  | zero => exact Regular.const _
  | succ n ih => exact ih.mul ((Regular.const (r^2)).mul (regularRad Z r (u n)))

theorem tilt_reg (hz : 0 < Z) (h : Tangent F Z C) (ha : 0 < a)
    (q : Count.Band u n a Z) (i : Interior F Z Z u n) : Regular Z Z (tilt F Z C) := by
  obtain ⟨g,reg,eq⟩ := tilt_series hz h q ha i
  refine ⟨fun x y _ => h.tilt_cont hz x y,?_⟩
  intro x y t
  apply (((Num.reg _ _ u n).mul reg).jet _ _ t).localEq
  apply ((radCont Z).upper t).imp
  intro l m e
  exact (eq l m (by grind)).symm

theorem invUpper (p : 0 < a) (e : b ≤ c*a) : b*a⁻¹ ≤ c := by
  apply (mul_le_mul_iff_of_pos_right p).mp
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  exact e

theorem powWeak (p : 0 ≤ a) (e : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact Count.product (High.pow_nn p n) p ih e

/-- Quantitative propagation to the inner disk. Insert n artificial
    factors at t, use the maximum principle with the denominator cut
    off in the hole, and evaluate at the original center. -/
theorem holeAnchor (hc : CompleteUnit R) (ht : 0 < t) (h : 4*t ≤ Z)
    (reg : Regular Z Z F) (fp : 0 < F Z 0)
    (edge : ∀ x y, rad Z x y = Z^2 → F x y ≤ 2^p*F Z 0)
    (size : (2*(p:R)+1)*Z < (n:R)*t) :
    ∃ x y, 16*rad t x y ≤ t^2 ∧ rad 0 x y ≤ 2*t^2 ∧ F Z 0 < F x y*2^(7*n) := by
  have hz : 0 < Z := by grind
  have z := square hz
  have m : 0 < cut Z t := mul_pos z (square ht)
  have eb := mul_pos (Moments.power_pos (show (0:R)<2 by grind) p) fp
  have ub := mul_le_mul_of_nonneg_right (twoPow R p) (show 0 ≤ F Z 0 by grind)
  have center := (centerHole ht h).1
  have r1 : Regular Z Z (top Z t) := (Regular.const 16).mul (denRegular Z Z t)
  have r2 : Regular Z Z (bot Z t) :=
    (Regular.const 16).mul ((Regular.const (Z^2)).mul (regularRad Z Z t))
  have e : ∀ i j, rad Z i j = Z^2 → F i j ≤ 2^p*F Z 0 ∧ top Z t i j = bot Z t i j := by
    intro i j a
    refine ⟨edge _ _ a,?_⟩
    have k := Count.defect Z Z t i j
    rw [show (Z-i)^2+j^2=Z^2 by unfold rad at a; grind] at k
    unfold top bot; grind
  apply Classical.byContradiction
  intro bad
  have hole : ∀ i j, rad Z i j ≤ Z^2 → bot Z t i j ≤ cut Z t →
      F i j*(top Z t i j*(cut Z t)⁻¹)^n ≤ 2^p*F Z 0 := by
    intro i j _ k
    obtain ⟨a,_,radial,q,g⟩ := holeBound ht h k
    have b : F i j*2^(7*n) ≤ F Z 0 := by
      by_cases w : F Z 0 < F i j*2^(7*n)
      · exact False.elim (bad ⟨i,j,a,radial,w⟩)
      grind
    have u := mul_nonneg q (show 0 ≤ (cut Z t)⁻¹ by have := inv_pos_iff.mpr m; grind)
    have w := powWeak u (invUpper m g) n
    rw [←Moments.pow_mul_exp,show (2:R)^7=128 by grind] at b
    by_cases nn : 0 ≤ F i j
    · have := mul_le_mul_of_nonneg_left w nn; grind
    have := mul_nonpos_of_nonpos_of_nonneg (show F i j ≤ 0 by grind) (High.pow_nn u n)
    grind
  have step := ringBound hc hz reg r1 r2 m (show 0 ≤ 2^p*F Z 0 by grind) e hole
    (show rad Z Z 0 ≤ Z^2 by unfold rad; grind) center
  have := mul_lt_mul_of_pos_right (centerPower ht h size) fp
  grind

#print axioms holeAnchor

end DiskProof
