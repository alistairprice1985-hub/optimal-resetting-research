import GapCount

/-! The zero count applies directly to mixed jets of the physical objective. -/
noncomputable section
open Real Filter Topology Set
namespace BrownianSpan
namespace Layout
variable {n : ℕ} (a : Layout n)

def excess (c q : ℝ) := -c + a.time q

theorem deltaIdentity {ν q : ℝ} (hν : 0 < ν) (hq : 0 < q) :
    a.delta ν q = (q*ν^2*a.transform q)*a.excess (1/ν^2) q := by
  have fp := a.transformPos a.hasSite q
  have he := a.defectOne ν q
  rw [delta,excess,time]
  field_simp
  linarith only [he]

theorem excessJets {ν q : ℝ} (hν : 0 < ν) (hq : 0 < q)
    {d : ℕ} (h : ∀ k < d, iteratedDeriv k (a.excess (1/ν^2)) q = 0) :
    ∀ k < d, iteratedDeriv k (a.delta ν) q = 0 := by
  let G := fun u => u*ν^2*a.transform u
  have id : a.delta ν =ᶠ[𝓝 q] (G*a.excess (1/ν^2)) := by
    filter_upwards [Ioi_mem_nhds hq] with t ht
    exact a.deltaIdentity hν ht
  intro k hk
  have hf : ContDiff ℝ k a.transform := by
    unfold transform
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))
  have sg : ContDiffAt ℝ k G q := (contDiffAt_id.mul contDiffAt_const).mul hf.contDiffAt
  have sd : ContDiffAt ℝ k (a.excess (1/ν^2)) q :=
    contDiffAt_const.add (a.smoothAt hq k)
  rw [id.iteratedDeriv_eq,iteratedDeriv_mul sg sd]
  exact Finset.sum_eq_zero (fun i _ => by rw [h _ (by omega : k-i < d),mul_zero])

theorem frequency {c : ℝ} (hc : 0 < c) : ∃ ν : ℝ, 0 < ν ∧ 1/ν^2 = c := by
  refine ⟨sqrt (1/c),sqrt_pos.mpr (one_div_pos.mpr hc),?_⟩
  rw [sq_sqrt (one_div_pos.mpr hc).le,one_div_one_div]

theorem contactCount {c : ℝ} (hc : 0 < c) {S : Finset ℝ} {d : ℝ → ℕ}
    (pos : ∀ z ∈ S, 0 < z)
    (h : ∀ z ∈ S, ∀ k < d z, iteratedDeriv k (a.excess c) z = 0) :
    ∑ z ∈ S, d z ≤ 2*n := by
  obtain ⟨ν,hν,rfl⟩ := frequency hc
  exact a.deltaCount hν (fun z hz => a.excessJets hν (pos z hz) (h z hz))

theorem timePos {q : ℝ} (hq : 0 < q) : 0 < a.time q := by
  have : Nonempty (Fin n) := ⟨⟨0,a.hasSite⟩⟩
  refine div_pos (sub_pos.mpr ?_) (mul_pos (sq_pos_of_pos hq)
    (a.transformPos a.hasSite q))
  refine lt_of_lt_of_eq ?_ a.total
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact mul_lt_of_lt_one_right (a.prob i)
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) (a.pos i)))

#print axioms contactCount
end Layout
end BrownianSpan

