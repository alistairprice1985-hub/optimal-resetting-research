import Factor
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}
open Field.IsOrdered

theorem powCompare {r : R} (hr : 0 ≤ r) (hu : r ≤ 1) {k d : Nat} (hk : k ≤ d) :
    0 ≤ r^k ∧ r^d ≤ r^k := by
  have h : ∀ j : Nat, 0 ≤ r^j := by
    intro j
    induction j with
    | zero => rw [Semiring.pow_zero]; exact zero_le_one
    | succ j ih => rw [Semiring.pow_succ]; exact mul_nonneg ih hr
  refine ⟨h k,?_⟩
  induction hk with
  | refl => grind
  | @step j _ ih =>
    have := mul_le_mul_of_nonneg_left hu (h j)
    rw [Semiring.pow_succ]
    grind

/-- N=n+1 transient states. For every sufficiently close stationary
    minimum in the positive quadrant, N ≥ 3 and r^(N-2) ≤ K t.
    The denominator may have arbitrary fixed finite degree. -/
theorem uniform (hp : Poly (n+1) p dp) (hq : Poly m q dq)
    (h0 : p 0 0 = 0) (nonzero : ∃ r, p 0 r ≠ 0) (den : q 0 0 ≠ 0) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      Minimum p q t r → 2 ≤ n ∧ r^(n-1) ≤ K*t := by
  obtain ⟨k,hk,c,hc,u,v,⟨A,ha,hu⟩,⟨B,hb,hv⟩,eq⟩ := decompose hp hq h0 nonzero den
  have ho := zero_lt_one (R:=R)
  have hp' : 0 < 2*A+2*B := by grind
  obtain ⟨δ,hδ,hupp,hsize⟩ := smaller ho (mul_pos hc (inv_pos_iff.mpr hp'))
  refine ⟨δ,2*B*c⁻¹,hδ,mul_pos (by grind) (inv_pos_iff.mpr hc),?_⟩
  intro t r ht ht' hr hr' hl
  have ht1 : t ≤ 1 := by grind
  have hr0 : 0 ≤ r := by grind
  have hr1 : r ≤ 1 := by grind
  have hr2 : -1 ≤ r := by grind
  have w : W p dp q dq t r = 0 := stationary hp hq ht ht1 hr2 hr1 hl
  have he := eq t r w
  have e := (lt_mul_inv_iff_mul_lt _ _ hp').mp hsize
  have a := mul_pos hδ ha
  have b := mul_pos hδ hb
  have f := mul_lt_mul_of_pos_right hr' ha
  have g := mul_lt_mul_of_pos_right ht' hb
  have lo := mul_le_mul_of_nonneg_left (hu t r ht ht1 hr2 hr1).1 hr0
  have hi := mul_le_mul_of_nonneg_left (hv t r ht ht1 hr2 hr1).2 ht
  have l : c ≤ 2*(c+r*u t r) := by grind
  obtain ⟨pk,cmp⟩ := powCompare hr0 hr1 (show k ≤ n-1 by omega)
  have l' := mul_le_mul_of_nonneg_left l pk
  have key : r^k*c ≤ 2*t*B := by grind
  have hkn : k ≠ 0 := by
    intro hz
    rw [hz,Semiring.pow_zero] at key
    grind
  refine ⟨by omega,?_⟩
  have z := mul_le_mul_of_nonneg_right cmp (show 0 ≤ c by grind)
  have ans := (le_mul_inv_iff_mul_le (r^(n-1)) (2*B*t) hc).mpr (by grind)
  grind

#print axioms uniform
end Upper
