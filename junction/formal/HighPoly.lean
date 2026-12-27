import HighProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {v : Nat → R}

theorem pow_nn (h : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg ih h

theorem pow_mono (h : 1 ≤ a) (u : k ≤ n) : a^k ≤ a^n := by
  induction n with
  | zero => rw [show k=0 by omega]; exact le_refl _
  | succ n ih =>
    by_cases b : k=n+1
    · rw [b]; exact le_refl _
    have t := mul_le_mul_of_nonneg_left h (pow_nn (show 0 ≤ a by grind) n)
    have p := ih (by omega)
    rw [Semiring.pow_succ]
    grind

/-- An explicit form of the polynomial path-growth estimate.
    v i = 1 / θ_i, in units with θ_i ≥ 1. -/
theorem partialPolynomial (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (tr : t ≤ 4*r) (d : Moments.partialSum (terms v r) n ≤ 4) :
    prod (factor v t) n ≤ 2^64*(1+t)^8 := by
  let f := fun i => intermediate (terms v r i)
  have nn : ∀ i, 0 ≤ v i := fun i => (h i).1
  have gn : ∀ i, 0 ≤ terms v r i := fun i => (unit hr (nn i)).1
  have pn : ∀ k, 0 < prod f k := by
    intro k
    induction k with
    | zero => exact zero_lt_one
    | succ k ih =>
      rw [prod]
      exact mul_pos ih (by have := intermediate_ge (gn k); unfold f; grind)
  have aux : ∀ k, ∃ j : Nat, (j:R) ≤ 2*Moments.partialSum (terms v r) k ∧
      prod (factor v t) k ≤ (prod f k)^64*(1+t)^j := by
    intro k
    induction k with
    | zero =>
      refine ⟨0,?_⟩
      simp only [Semiring.natCast_zero,prod,Moments.partialSum,Semiring.pow_zero]; grind
    | succ k ih =>
      obtain ⟨j,p,q⟩ := ih
      have u := gn k
      have w : terms v r k * (1+r*v k) = r*v k := clearContrib hr (nn k)
      have y := mul_nonneg ht (nn k)
      have e : 0 ≤ factor v t k := by unfold factor; grind
      have b : 1+8*terms v r k ≤ (f k)^64 := boost u
      by_cases l : r*v k ≤ 1
      · have t1 := mul_le_mul_of_nonneg_left l u
        have t2 := mul_le_mul_of_nonneg_right tr (nn k)
        have le : factor v t k ≤ (f k)^64 := by unfold factor; grind
        have m := Count.product (nonnegFactors nn ht k) e q le
        refine ⟨j,?_,?_⟩
        · rw [Moments.partialSum]; grind
        · simp only [prod,Moments.pow_mul_base]; grind
      have fr : 1 ≤ 2*terms v r k := by
        have p0 : terms v r k ≤ 1 := (unit hr (nn k)).2.1
        have j1 := mul_le_mul_of_nonneg_left (show 1 ≤ r*v k by grind)
          (show 0 ≤ 1-terms v r k by grind)
        grind
      have g := mul_le_mul_of_nonneg_left (h k).2 ht
      have g1 := mul_le_mul_of_nonneg_right (show 1 ≤ (f k)^64 by grind)
        (show 0 ≤ 1+t by grind)
      have le : factor v t k ≤ (f k)^64*(1+t) := by unfold factor; grind
      have m := Count.product (nonnegFactors nn ht k) e q le
      refine ⟨j+1,?_,?_⟩
      · rw [Moments.partialSum,Semiring.natCast_succ]; grind
      · rw [prod,prod,Moments.pow_mul_base,Semiring.pow_succ (1+t) j]; grind
  obtain ⟨j,p,q⟩ := aux n
  have m : j ≤ 8 := by
    by_cases l : 8 < j
    · have a := natCast_lt_natCast_of_lt (R:=R) 8 j l
      rw [show ((8:Nat):R)=8 from Semiring.natCast_eq_ofNat 8] at a
      grind
    omega
  have b : prod f n ≤ 2 := scaledProduct gn d
  exact le_trans q (Count.product (pow_nn (by have := pn n; grind) 64)
    (pow_nn (by grind) j) (Moments.pow_le (pn n) b 64) (pow_mono (by grind) m))

#print axioms partialPolynomial

end High
