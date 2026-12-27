import GapPotential

/-! Vanishing ordinary time derivatives imply exact potential moments. -/
noncomputable section
open Real Set Filter Topology
namespace BrownianSpan
namespace Layout
variable {n m : ℕ} (a : Layout n)

include a in
theorem hasSite : 0 < n := by
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  have e := a.total
  simp at e

theorem transformBelow : a.transform 1 < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0,a.hasSite⟩⟩
  refine lt_of_lt_of_eq ?_ a.total
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  rw [neg_one_mul]
  exact mul_lt_of_lt_one_right (a.prob i) (exp_lt_one_iff.mpr (neg_neg_of_pos (a.pos i)))

theorem timePositive : 0 < a.time 1 :=
  div_pos (sub_pos.mpr a.transformBelow)
    (mul_pos (sq_pos_of_pos zero_lt_one) (a.transformPos a.hasSite 1))

theorem smoothTime (k : ℕ) : ContDiffAt ℝ k a.time 1 :=
  (contDiffAt_const.sub (a.smoothTransform k)).div
    ((contDiffAt_id.pow 2).mul (a.smoothTransform k))
    (mul_pos (sq_pos_of_pos zero_lt_one) (a.transformPos a.hasSite 1)).ne'

def Flat (m : ℕ) :=
  ∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k a.time 1 = 0

theorem flatPotential (h : a.Flat m) : ∃ ν : ℝ, 0 < ν ∧ a.PotentialExact ν m := by
  let ν := Real.sqrt (1/a.time 1)
  have hν : 0 < ν := sqrt_pos.mpr (one_div_pos.mpr a.timePositive)
  have eq : a.time 1 = 1/ν^2 := by
    rw [show ν^2 = 1/a.time 1 from Real.sq_sqrt (one_div_pos.mpr a.timePositive).le,
      one_div_one_div]
  let G := fun q => q*ν^2*a.transform q
  let D := fun q => -a.time 1 + a.time q
  have id : a.delta ν =ᶠ[𝓝 1] (G*D) := by
    filter_upwards [a.timeIdentity ν a.hasSite hν, Ioi_mem_nhds zero_lt_one] with q tq hq
    have f := a.transformPos a.hasSite q
    have p : 0 < q := hq
    simp only [G,D,Pi.mul_apply,tq,eq,multiplier]
    field_simp
    ring
  refine ⟨ν,hν,a.potentialExact ν (a.annihilatesOfJets ν ?_)⟩
  intro k hk
  have sg : ContDiffAt ℝ k G 1 :=
    (contDiffAt_id.mul contDiffAt_const).mul (a.smoothTransform k)
  have sd : ContDiffAt ℝ k D 1 := contDiffAt_const.add (a.smoothTime k)
  have vanish (j : ℕ) (hj : j ≤ k) : iteratedDeriv j D 1 = 0 := by
    cases j with
    | zero => simp [D]
    | succ j =>
      unfold D
      rw [iteratedDeriv_const_add (Nat.succ_pos _),h _ (Nat.succ_pos _) (by omega)]
  rw [id.iteratedDeriv_eq,iteratedDeriv_mul sg sd]
  exact Finset.sum_eq_zero (fun i _ => by rw [vanish _ (Nat.sub_le k i),mul_zero])

#print axioms flatPotential
end Layout
end BrownianSpan

