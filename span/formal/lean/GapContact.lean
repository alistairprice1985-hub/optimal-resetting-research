import GapJets

/-! Transfer the exact contact order to the physical mean-time function. -/
noncomputable section
open Real Filter Set Topology
namespace BrownianSpan
namespace Layout
variable {m : ℕ} (a : Layout m) (ν : ℝ)

theorem smoothTransform (k : ℕ) : ContDiffAt ℝ k a.transform 1 := by
  suffices ContDiff ℝ k a.transform from this.contDiffAt
  unfold transform
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))

theorem smoothDelta (k : ℕ) : ContDiffAt ℝ k (a.delta ν) 1 := by
  have h : ContDiffAt ℝ k (fun q : ℝ => (ν^2 - (ν^2 + q^2) * a.transform q)/q) 1 :=
    (contDiffAt_const.sub ((contDiffAt_const.add (contDiffAt_id.pow 2)).mul
       (a.smoothTransform k))).div contDiffAt_id one_ne_zero
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds zero_lt_one] with q hq
  rw [delta,eq_div_iff (ne_of_gt hq),mul_comm,a.defectOne]

def multiplier (q : ℝ) := 1/(q*ν^2*a.transform q)

theorem smoothMultiplier (hm : 0 < m) (hν : 0 < ν) (k : ℕ) :
    ContDiffAt ℝ k (a.multiplier ν) 1 :=
  contDiffAt_const.div ((contDiffAt_id.mul contDiffAt_const).mul (a.smoothTransform k))
    (mul_pos (mul_pos zero_lt_one (sq_pos_of_pos hν)) (a.transformPos hm 1)).ne'

theorem timeIdentity (hm : 0 < m) (hν : 0 < ν) :
    a.time =ᶠ[𝓝 1] (fun q => 1/ν^2 + (a.multiplier ν * a.delta ν) q) := by
  filter_upwards [Ioi_mem_nhds zero_lt_one] with q hq
  have hp : 0 < q := hq
  have fp := a.transformPos hm q
  have he := a.defectOne ν q
  rw [time,Pi.mul_apply,multiplier,delta]
  field_simp
  linarith only [he]

theorem timeJet (hm : 0 < m) (hν : 0 < ν) (h : a.tilt.Matches ν (2*m))
    {k : ℕ} (hk : 0 < k) (kn : k ≤ 2*m) :
    iteratedDeriv k a.time 1 = a.multiplier ν 1 * iteratedDeriv k (a.delta ν) 1 := by
  rw [(a.timeIdentity ν hm hν).iteratedDeriv_eq,iteratedDeriv_const_add hk,
      iteratedDeriv_mul (a.smoothMultiplier ν hm hν k) (a.smoothDelta ν k)]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ ne
    rw [a.lowJets ν h (by omega : k-i < 2*m),mul_zero]

theorem exactOrder (hm : 0 < m) (hν : 0 < ν) (h : a.tilt.Matches ν (2*m)) :
    (∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k a.time 1 = 0) ∧
      0 < iteratedDeriv (2*m) a.time 1 := by
  constructor
  · intro k hk kn
    rw [a.timeJet ν hm hν h hk kn.le,a.lowJets ν h kn,mul_zero]
  · rw [a.timeJet ν hm hν h (by omega) le_rfl]
    exact mul_pos (one_div_pos.mpr
      (mul_pos (mul_pos zero_lt_one (sq_pos_of_pos hν)) (a.transformPos hm 1)))
        (a.highJet ν hm hν h)

#print axioms exactOrder
end Layout
end BrownianSpan

