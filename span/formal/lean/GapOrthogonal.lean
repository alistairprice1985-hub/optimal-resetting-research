import GapIntegral

/-! Orthogonality of the parameter-one Laguerre family and an exact quadrature
sign test on polynomials of degree < 2n. -/

noncomputable section
open Real Polynomial
namespace BrownianSpan

theorem lagOneMoment (n k : ℕ) :
    unweighted.w (lagOne (n+1)*X^k) =
      ((n:ℝ)-(k:ℝ)) * unweighted.w (lagOne n * X^k) := by
  have h := rawDerivative (X^(k+2)*lagOne n)
  have e : derivative (X^(k+2)*lagOne n) - X^(k+2)*lagOne n =
      X * (lagOne (n+1)*X^k - C ((n:ℝ)-(k:ℝ)) * (lagOne n * X^k)) := by
    rw [derivative_mul, derivative_X_pow, lagOneNext, nextLag, map_sub, map_natCast,
      map_natCast, map_natCast]
    rw [show k+2-1=k+1 by omega]
    push_cast
    ring
  rw [e, ← Kernel.w_eq, map_sub, Kernel.w_C_mul] at h
  simp only [eval_mul,eval_pow,eval_X,zero_pow (by omega : k+2 ≠ 0),zero_mul,neg_zero] at h
  exact sub_eq_zero.mp h

theorem lagOnePower {n k : ℕ} (hk : k < n) :
    unweighted.w (lagOne n * X^k) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lagOneMoment]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h|h
    · simp [h]
    rw [ih h,mul_zero]

theorem lagOrthogonal {n : ℕ} {P : ℝ[X]} (hP : P.natDegree < n) :
    unweighted.w (lagOne n * P) = 0 := by
  rw [P.as_sum_range_C_mul_X_pow' hP, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [mul_left_comm, Kernel.w_C_mul, lagOnePower (Finset.mem_range.mp hk), mul_zero]

theorem lagOneDegree (n : ℕ) : (lagOne n).natDegree = n := by
  obtain ⟨hr,hdeg,_⟩ := lagOneData n
  obtain ⟨s,ns,sp⟩ := hr
  have hs : s.val ≤ (lagOne n).roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    exact fun x hx => (mem_roots (lagOneNe n)).mpr (sp x hx).2
  have h := (Multiset.card_le_card hs).trans (card_roots' _)
  rw [Finset.card_val,ns] at h
  exact le_antisymm hdeg h

theorem divisibleOnRoots {n : ℕ} {P : ℝ[X]} (hp : P ≠ 0)
    (zero : ∀ x, eval x (lagOne n) = 0 → eval x P = 0) :
    lagOne n ∣ P := by
  obtain ⟨s,_,_,se,fac⟩ := exactRoots (lagOneData n).1 (lagOneData n).2.1 (lagOneNe n)
  have sub : s.val ≤ P.roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro x hx
    exact (mem_roots hp).mpr (zero x ((se x).mp hx))
  have dv : (∏ x ∈ s, (X-C x)) ∣ P := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).mpr sub
  obtain ⟨q,hq⟩ := dv
  have nz := leadingCoeff_ne_zero.mpr (lagOneNe n)
  refine ⟨C (lagOne n).leadingCoeff⁻¹ * q, ?_⟩
  calc
    P = C ((lagOne n).leadingCoeff * (lagOne n).leadingCoeff⁻¹) *
        ((∏ x ∈ s, (X-C x)) * q) := by rw [mul_inv_cancel₀ nz,map_one,one_mul,hq]
    _ = (C (lagOne n).leadingCoeff * (∏ x ∈ s, (X-C x))) *
          (C (lagOne n).leadingCoeff⁻¹ * q) := by rw [map_mul]; ring
    _ = _ := by rw [← fac]

theorem vanishingMoment {n : ℕ} {P : ℝ[X]} (hP : P.natDegree < 2*n)
    (zero : ∀ x, eval x (lagOne n) = 0 → eval x P = 0) :
    unweighted.w P = 0 := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨q,eq⟩ := divisibleOnRoots hp zero
  have nz : q ≠ 0 := by intro h; rw [eq,h,mul_zero] at hp; contradiction
  rw [eq, natDegree_mul (lagOneNe _) nz, lagOneDegree] at hP
  rw [eq]
  exact lagOrthogonal (by omega)

#print axioms vanishingMoment
end BrownianSpan
