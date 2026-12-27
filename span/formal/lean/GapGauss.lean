import GapOrthogonal

/-! A finite quadrature comparison proved by polynomial interpolation. -/
noncomputable section
open Real Polynomial MeasureTheory Set Filter
namespace BrownianSpan

def selector (s : Finset ℝ) (x : ℝ) : ℝ[X] :=
  ∏ y ∈ s.erase x, (X-C y)

theorem selectorDegree {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) :
    (selector s x).natDegree ≤ s.card-1 := by
  unfold selector
  apply le_trans (natDegree_prod_le _ _)
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hx, Nat.cast_id]
  <;> exact le_rfl

theorem selectorNe (s : Finset ℝ) (x : ℝ) : eval x (selector s x) ≠ 0 := by
  rw [selector, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro y hy
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm

theorem selectorZero {s : Finset ℝ} {x y : ℝ} (hx : x ∈ s) (ne : y ≠ x) :
    eval x (selector s y) = 0 := by
  rw [selector,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,hx⟩)
    (by rw [eval_sub,eval_X,eval_C,sub_self])

theorem interpolate (s : Finset ℝ) (f : ℝ → ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ s.card-1 ∧ ∀ x ∈ s, eval x Q = f x := by
  let T (x : ℝ) := C (f x / eval x (selector s x)) * selector s x
  refine ⟨∑ x ∈ s, T x, natDegree_sum_le_of_forall_le s T ?_, ?_⟩
  · intro x hx
    exact (natDegree_C_mul_le _ _).trans (selectorDegree hx)
  intro x hx
  rw [eval_finset_sum, Finset.sum_eq_single_of_mem x hx]
  · exact (eval_C_mul.trans (div_mul_cancel₀ _ (selectorNe s x)))
  intro y _ hne
  dsimp [T]
  rw [eval_C_mul,selectorZero hx hne,mul_zero]

theorem gaussSign {n : ℕ} (hn : 0 < n) {P : ℝ[X]} (hp : P.natDegree < 2*n)
    (h : ∀ x, eval x (lagOne n) = 0 → 0 ≤ eval x P) :
    0 ≤ unweighted.w P := by
  obtain ⟨s,hs,_,se,_⟩ := exactRoots (lagOneData n).1 (lagOneData n).2.1 (lagOneNe n)
  obtain ⟨Q,hQ,q⟩ := interpolate s (fun x => √(eval x P))
  rw [hs] at hQ
  have hd : (P - Q^2).natDegree < 2*n := by
    have hq : (Q^2).natDegree ≤ 2*Q.natDegree := natDegree_pow_le
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp (by omega))
  have hv : unweighted.w (P-Q^2) = 0 := by
    apply vanishingMoment hd
    intro x hx
    rw [eval_sub, eval_pow, q x ((se x).mpr hx),sq_sqrt (h x hx),sub_self]
  rw [map_sub] at hv
  rw [sub_eq_zero.mp hv]
  exact Kernel.w_sq Q

#print axioms gaussSign
end BrownianSpan
