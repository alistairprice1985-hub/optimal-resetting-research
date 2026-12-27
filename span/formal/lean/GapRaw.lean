import GapTheorem

/-! Parameter-zero orthogonality and the two ordinary extreme test polynomials. -/
noncomputable section
open Real Polynomial Set
namespace BrownianSpan

theorem lagMoment (n k : ℕ) :
    unweighted.raw (lag (n+1)*X^k) =
      ((n:ℝ)-(k:ℝ)) * unweighted.raw (lag n * X^k) := by
  have h := rawDerivative (X^(k+1)*lag n)
  have e : derivative (X^(k+1)*lag n) - X^(k+1)*lag n =
      lag (n+1)*X^k - C ((n:ℝ)-(k:ℝ)) * (lag n * X^k) := by
    rw [derivative_mul, derivative_X_pow, lagStep,map_sub,map_natCast,map_natCast,map_natCast,
      Nat.add_sub_cancel]
    push_cast
    ring
  rw [e,map_sub,formC] at h
  simp only [eval_mul,eval_pow,eval_X,zero_pow (by omega : k+1 ≠ 0),zero_mul,neg_zero] at h
  exact sub_eq_zero.mp h

theorem lagPower {n k : ℕ} (hk : k < n) :
    unweighted.raw (lag n * X^k) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lagMoment]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h|h
    · simp [h]
    rw [ih h,mul_zero]

theorem lagRawOrthogonal {n : ℕ} {P : ℝ[X]} (hP : P.natDegree < n) :
    unweighted.raw (lag n * P) = 0 := by
  rw [P.as_sum_range_C_mul_X_pow' hP, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [mul_left_comm,formC,lagPower (Finset.mem_range.mp hk),mul_zero]

theorem trialPolynomial {m : ℕ} {v : ℝ} {Q : ℝ[X]} {L : ℝ[X] →ₗ[ℝ] ℝ}
    (deg : Q.natDegree ≤ m) (ne : Q ≠ 0) (root : eval v Q = 0)
    (orth : ∀ P : ℝ[X], P.natDegree < m → L (Q*P) = 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < m ∧ L ((X-C v)*P^2) = 0 := by
  obtain ⟨P,hp⟩ := dvd_iff_isRoot.mpr (show IsRoot Q v from root)
  have nz : P ≠ 0 := fun h => ne (by rw [hp,h,mul_zero])
  rw [hp,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] at deg
  have d : P.natDegree < m := by omega
  exact ⟨P,nz,d,by rw [sq,←mul_assoc,←hp]; exact orth P d⟩

theorem trialUpper {m : ℕ} {v : ℝ} (h : eval v (lag m) = 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < m ∧ unweighted.raw ((X-C v)*P^2) = 0 :=
  trialPolynomial (lagData m).2.1 (lagNe m) h (fun _ d => lagRawOrthogonal d)

theorem trialLower {m : ℕ} {u : ℝ} (h : eval u (lagOne m) = 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < m ∧ unweighted.w ((X-C u)*P^2) = 0 :=
  trialPolynomial (lagOneData m).2.1 (lagOneNe m) h (fun _ d => lagOrthogonal d)

#print axioms trialUpper
#print axioms trialLower
end BrownianSpan

