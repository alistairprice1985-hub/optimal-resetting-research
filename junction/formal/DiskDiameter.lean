import DiskAxis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {F G : Plane R} {C : R} {u : Nat → R}

theorem halfDisk (ht : 0 < t) (h : 4*t ≤ Z) (hr : 2*r=t) (q : rad t x y ≤ r^2) :
    r ≤ x ∧ x ≤ 3*r ∧ rad Z x y < Z^2 := by
  subst t
  have pr : 0 < r := by grind
  have s := sq_nonneg (a:=x-2*r)
  have v := sq_nonneg (a:=y)
  have j := sq_nonneg (a:=x-r)
  have k := sq_nonneg (a:=x-3*r)
  have b : r ≤ x := (mul_le_mul_iff_of_pos_left pr).mp (by unfold rad at q; grind)
  have a : x ≤ 3*r := (mul_le_mul_iff_of_pos_left pr).mp (by unfold rad at q; grind)
  have := mul_le_mul_of_nonneg_right (show 8*r ≤ Z by grind) (show 0 ≤ x by grind)
  have := square pr
  unfold rad at *
  grind

/-- Passing from a disk to a real interval via a reflected pole.
    No derivative bounds or integration enter this step. -/
theorem diameter (hc : CompleteUnit R) (ht : 0 < t) (h : 4*t ≤ Z)
    (hr : 2*r=t) (reg : Regular Z Z F) (fp : 0 < F Z 0)
    (edge : ∀ x y, rad Z x y = Z^2 → F x y ≤ 2^p*F Z 0)
    (size : (2*(p:R)+1)*Z < (n:R)*t) :
    ∃ a, r ≤ a ∧ a ≤ 3*r ∧ F Z 0 < F a 0 * 2^(6*(7*n+p)) := by
  have hz : 0 < Z := by grind
  have pr : 0 < r := by grind
  obtain ⟨x,y,l,_,g⟩ := holeAnchor hc ht h reg fp edge size
  have eb := mul_pos (Moments.power_pos (show (0:R)<2 by grind) p) fp
  let N := 7*n+p
  let Q := fun i j => 64*t^2*(shield t i j)⁻¹
  let W := fun i j => F i j*(Q i j)^N
  have cd (i j : R) (k : rad t i j ≤ r^2) : Cont W i j := by
    have m := (halfDisk ht h hr k).2.2
    exact (reg.cont i j (by grind)).mul (((Cont.const _).mul
      ((shieldCont _ _ _).inv (shieldPower ht N i j).1)).pow N)
  have outer (i j : R) (k : rad t i j = r^2) : W i j ≤ 2^p*F Z 0 := by
    have m := (halfDisk ht h hr (show rad t i j ≤ r^2 by grind)).2.2
    have u := maxPrinciple hc hz reg (show 0 ≤ 2^p*F Z 0 by grind) edge
      (show rad Z i j ≤ Z^2 by grind)
    obtain ⟨_,nn,_,small,_⟩ := shieldPower ht N i j
    have v := mul_le_mul_of_nonneg_right u (High.pow_nn nn N)
    have w := mul_le_mul_of_nonneg_left (small (by grind)) (show 0 ≤ 2^p*F Z 0 by grind)
    unfold W Q; grind
  apply Classical.byContradiction
  intro bad
  have j (i b : R) (q : rad t i b < r^2) (k : 2^p*F Z 0 < W i b) : LogJet W i b := by
    obtain ⟨a,c,d⟩ := halfDisk ht h hr (show rad t i b ≤ r^2 by grind)
    obtain ⟨pp,nn,top,_,_⟩ := shieldPower ht N i b
    have nz : b ≠ 0 := by
      intro e
      have v := High.pow_nn nn N
      have w := mul_le_mul_of_nonneg_right (twoPow R p) (show 0 ≤ F Z 0 by grind)
      have f : 0 < F i b := (mul_lt_mul_iff_of_pos_right
        (Moments.power_pos (mul_pos (show 0 < 64*t^2 by have := square ht; grind)
          (inv_pos_iff.mpr pp)) N)).mp (by unfold W Q at k; grind)
      have := mul_le_mul_of_nonneg_left top (show 0 ≤ F i b by grind)
      have lo : F Z 0 < F i b*2^(6*N) := lt_of_le_of_lt (show F Z 0 ≤ 2^p*F Z 0 by grind)
        (lt_of_lt_of_le k this)
      rw [e] at lo
      exact bad ⟨i,a,c,lo⟩
    exact (reg.jet i b d).mul (((LogJet.const _).mul ((shieldLog _ _ nz).inv pp)).pow N)
  have v := maxIf hc pr cd j (show 0 ≤ 2^p*F Z 0 by grind) outer
    (show rad t x y ≤ r^2 by rw [←hr] at l ⊢; have := square pr; grind)
  have w := mul_lt_mul_of_pos_left g (Moments.power_pos (show (0:R)<2 by grind) p)
  have pos : 0 < F x y := (mul_lt_mul_iff_of_pos_right
    (Moments.power_pos (show (0:R)<2 by grind) (7*n))).mp (by grind)
  have b := mul_le_mul_of_nonneg_left ((shieldPower ht N x y).2.2.2.2 l)
    (show 0 ≤ F x y by grind)
  unfold W Q at v
  unfold N at b v
  rw [Semiring.pow_add] at b
  grind

end DiskProof
