import DiskMax
import DiskFactors
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Count
variable {u : Nat → R} {F G : Plane R}

/-- G is the squared modulus after deflating the specified real zeros.
    The normalization multiplies each squared factor by r². -/
def Deflated (Z r : R) (u : Nat → R) (n : Nat) (F : Plane R) :=
  ∃ G, Regular Z r G ∧ ∀ x y, rad Z x y ≤ r^2 → F x y = Num r u n x y*G x y

theorem productBound (hc : CompleteUnit R) (hr : 0 < r)
    (h : Deflated Z r u n F) (pt : rad Z w v ≤ r^2)
    (e : Num r u n w v = A * Den Z r u n w v)
    (pos : 0 < F w v) (na : 0 ≤ A) (nb : 0 ≤ B)
    (edge : ∀ x y, rad Z x y = r^2 → F x y ≤ B * F w v) :
    1 ≤ A*B := by
  obtain ⟨G,g,f⟩ := h
  have m : Den Z r u n w v*G w v ≤ B*F w v := by
    apply maxPrinciple hc hr ((Den.reg Z r u n).mul g) (mul_nonneg nb (by grind)) _ pt
    intro x y q
    have l := edge x y q
    rw [f x y (by grind),boundary q] at l
    exact l
  have k := mul_le_mul_of_nonneg_left m na
  have id := f w v pt
  rw [e] at id
  apply (mul_le_mul_iff_of_pos_right pos).mp
  grind

theorem blaschke (hc : CompleteUnit R) (d : Disk Z a w v r) (q : Band u n a Z)
    (h : Deflated Z r u n F) (pos : 0 < F w v) (pay : (p:R) ≤ B)
    (edge : ∀ x y, rad Z x y = r^2 → F x y ≤ 2^p*F w v) :
    Blaschke u n Z a B := by
  have az := d.size
  have pa := d.pos
  have h1 := d.radius
  have h2 := d.anchor
  have := mul_pos (show 0 < Z by grind) pa
  have pt : rad Z w v ≤ r^2 := by unfold rad; grind
  have t := Moments.power_pos (show (0:R) < 2 by grind) p
  refine ⟨w,v,r,d,p,pay,productBound hc (by grind) h pt (atAnchor d q) pos ?_ (by grind) edge⟩
  exact prod_nn (fun i hi => (d.budget (q i hi).1 (q i hi).2).1)

theorem twoPow (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [OrderedRing R] (n : Nat) : (1:R) ≤ 2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact le_refl _
  | succ n ih => rw [Semiring.pow_succ]; exact Count.one ih (by grind)

theorem jensen (hc : CompleteUnit R) (hz : 0 < Z) (q : Band u n a Z)
    (h : Deflated Z Z u n F) (pos : 0 < F Z 0) (pay : (p:R) ≤ A)
    (edge : ∀ x y, rad Z x y = Z^2 → F x y ≤ 2^p*F Z 0) :
    Jensen u n Z A := by
  have pt : rad Z Z 0 ≤ Z^2 := by have := sq_nonneg (a:=Z); unfold rad; grind
  have t := Moments.power_pos (show (0:R) < 2 by grind) p
  have l : 0 ≤ prod (fun i => 1-u i/Z) n := by
    apply prod_nn
    intro i hi
    have := (q i hi).2
    apply (mul_le_mul_iff_of_pos_right hz).mp
    rw [Field.div_eq_mul_inv]
    have := Field.inv_mul_cancel (a:=Z) (by grind)
    rw [show (1-u i*Z⁻¹)*Z = Z-u i by grind]
    grind
  refine ⟨p,pay,?_⟩
  by_cases z : 1 ≤ prod (fun i => 1-u i/Z) n
  · exact Count.one z (twoPow R p)
  have v := productBound hc hz h pt (atCenter hz) pos sq_nonneg (by grind) edge
  have b := mul_le_mul_of_nonneg_left
    (show prod (fun i => 1-u i/Z) n ≤ 1 by grind) l
  have := mul_le_mul_of_nonneg_right b (show (0:R) ≤ 2^p by grind)
  grind

#print axioms blaschke
#print axioms jensen

end DiskProof
