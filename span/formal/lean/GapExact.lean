import GapCover

/-! Saturation at the finite bound forces exact orders with no other zeros. -/
noncomputable section
open Real Set Filter Topology Polynomial
namespace BrownianSpan
namespace Layout
variable {n : ℕ} (a : Layout n) {ν : ℝ}

theorem chainDelta (ν : ℝ) : Chain (fun k => iteratedDeriv k (a.delta ν)) := by
  intro k q
  dsimp only
  rw [iteratedDeriv_succ,deltaDeriv]
  exact ((a.defectDiff ν q (X^k)).const_mul ((-1:ℝ)^k)).differentiableAt.hasDerivAt

theorem deltaAtZero (hν : 0 < ν) : 0 < a.delta ν 0 := by
  have : Nonempty (Fin n) := ⟨⟨0,a.hasSite⟩⟩
  simp only [delta,defect,LinearMap.coe_mk,AddHom.coe_mk,derivative_one,eval_zero,
    zero_mul,sub_zero,mul_zero]
  refine Finset.sum_pos (fun i _ => mul_pos (a.prob i) (mul_pos (sq_pos_of_pos hν) ?_))
    Finset.univ_nonempty
  simpa only [one_pow] using segmentSquarePos (a.pos i) 0
    (P:=1) (by simp)

theorem exactOrders (hν : 0 < ν) {S : Finset ℝ} {d : ℝ → ℕ}
    (size : ∑ z ∈ S, d z = 2*n)
    (h : ∀ z ∈ S, ∀ k < d z, iteratedDeriv k (a.delta ν) z = 0) :
    (∀ z, a.delta ν z = 0 → z ∈ S) ∧
    (∀ z ∈ S, iteratedDeriv (d z) (a.delta ν) z ≠ 0) := by
  classical
  constructor
  · intro z hz
    by_contra ne
    let e := fun y => if y=z then 1 else d y
    have he : ∀ y ∈ insert z S, ∀ k < e y, iteratedDeriv k (a.delta ν) y = 0 := by
      intro y hy k hk
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simp only [e,if_true] at hk
        simpa [show k=0 by omega] using hz
      · rw [show e y=d y from if_neg (fun (eq : y=z) => ne (eq ▸ hy))] at hk
        exact h y hy k hk
    have eq : ∑ y ∈ S, e y = 2*n := by
      rw [←size]
      exact Finset.sum_congr rfl (fun y hy => if_neg (fun (ey : y=z) => ne (ey ▸ hy)))
    have cap := a.deltaCount hν he
    rw [Finset.sum_insert ne,eq,show e z = 1 from if_pos rfl] at cap
    omega
  · intro z hz e
    let w := fun y => d y + if z=y then 1 else 0
    have he : ∀ y ∈ S, ∀ k < w y, iteratedDeriv k (a.delta ν) y = 0 := by
      intro y hy k hk
      by_cases eq : z=y
      · subst y
        simp only [w,if_true] at hk
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
        · exact e
        · exact h z hz k lt
      · simp only [w,if_neg eq,add_zero] at hk
        exact h y hy k hk
    have cap := a.deltaCount hν he
    simp only [w,Finset.sum_add_distrib,size,Finset.sum_ite_eq,if_pos hz] at cap
    omega

#print axioms chainDelta
#print axioms deltaAtZero
#print axioms exactOrders
end Layout
end BrownianSpan

