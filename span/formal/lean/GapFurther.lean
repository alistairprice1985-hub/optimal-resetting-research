import GapBase

/-! A one-step extension of orthogonal polynomials using cardinal polynomials. -/
noncomputable section
open Polynomial
namespace BrownianSpan

def extend (s : Finset ℝ) (c : ℝ) (d : ℝ → ℝ) : ℝ[X] :=
  (X-C c)*base s - ∑ i ∈ s, C (d i) * selector s i

theorem extendAt {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) (c : ℝ) (d : ℝ → ℝ) :
    eval x (extend s c d) = -d x * eval x (selector s x) := by
  rw [extend,eval_sub,eval_mul, baseZero hx, mul_zero,zero_sub,eval_finset_sum,
    Finset.sum_eq_single_of_mem x hx, eval_C_mul, neg_mul]
  intro y _ ne
  rw [eval_C_mul, selectorZero hx ne, mul_zero]

theorem extendDegree (s : Finset ℝ) (c : ℝ) (d : ℝ → ℝ) :
    (extend s c d).natDegree ≤ s.card+1 := by
  unfold extend
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C,baseDegree]; omega)
  apply natDegree_sum_le_of_forall_le
  intro x hx
  exact (natDegree_C_mul_le _ _).trans ((selectorDegree hx).trans (by omega))

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {s : Finset ℝ}

private theorem correction (c : ℝ) (d : ℝ → ℝ) (Q : ℝ[X]) :
    L (extend s c d * Q) = L ((X-C c)*base s*Q) -
      ∑ i ∈ s, d i * L (selector s i * Q) := by
  rw [extend, sub_mul, map_sub, Finset.sum_mul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,formC]

theorem stepOrtho {m : ℕ} (h : orthogonal L s) (pos : strictForm L m) (hs : s.card < m) :
    ∃ (c : ℝ) (d : ℝ → ℝ), (∀ i ∈ s, 0 < d i) ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ s.card → L (extend s c d * Q) = 0 := by
  let H := L (base s ^ 2)
  let c := L (X * base s ^ 2) / H
  let d := fun i => H / L (selector s i ^ 2)
  have hp : 0 < H := pos _ ((baseDegree s).trans_lt hs) (baseNe s)
  have hq : ∀ x ∈ s, 0 < L (selector s x ^ 2) := by
    intro x hx
    apply pos _ ((selectorDegree hx).trans_lt (by omega))
    intro hz
    apply selectorNe s x
    rw [hz,eval_zero]
  have zeroBase : L (extend s c d * base s) = 0 := by
    rw [correction, Finset.sum_eq_zero]
    · rw [sub_zero,show (X-C c)*base s*base s = X*base s^2-C c*base s^2 by ring,
        map_sub,formC]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
    intro i hi
    rw [mul_comm (selector s i),h.selector hi,mul_zero]
  have zeroSelect : ∀ x ∈ s, L (extend s c d * selector s x) = 0 := by
    intro x hx
    rw [correction, Finset.sum_eq_single_of_mem x hx]
    · have eq : (X-C c)*base s*selector s x = base s ^ 2 +
        C (x-c) * (base s * selector s x) := by
        rw [baseAt hx,map_sub]
        ring
      rw [eq, map_add, formC, h.selector hx, mul_zero, add_zero,←sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ H (hq x hx).ne').symm
    intro y hy ne
    rw [h.cross hx hy ne,mul_zero]
  refine ⟨c,d,fun x hx => div_pos hp (hq x hx),?_⟩
  intro Q hQ
  obtain ⟨a,v,e⟩ := spanBase hQ
  rw [e,mul_add,map_add,mul_left_comm (extend s c d) (C a),formC,zeroBase,mul_zero,zero_add,
    Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mul_left_comm,formC,zeroSelect i hi,mul_zero]

#print axioms stepOrtho
end BrownianSpan
