import GapExact

/-! All prescribed even contacts in a saturated finite law are exact and
global. In particular this covers any prescribed mixture of even orders. -/
noncomputable section
open Real Filter Topology Set
namespace BrownianSpan
namespace Layout
variable {n : ℕ} (a : Layout n)

theorem deltaSaturation {ν : ℝ} (hν : 0 < ν) {S : Finset ℝ} {d : ℝ → ℕ}
    (size : ∑ z ∈ S, d z = n)
    (h : ∀ z ∈ S, ∀ k < 2*d z, iteratedDeriv k (a.delta ν) z = 0) :
    (∀ z, z ∉ S → 0 < a.delta ν z) ∧
    (∀ z ∈ S, iteratedDeriv (2*d z) (a.delta ν) z ≠ 0) := by
  have sz : ∑ z ∈ S, 2*d z = 2*n := by rw [← Finset.mul_sum,size]
  obtain ⟨finite,lead⟩ := a.exactOrders hν (d:=fun z => 2*d z) sz h
  have nn : ∀ z, 0 ≤ a.delta ν z := by
    apply constantSide (a.deltaAtZero hν) finite
    intro z
    by_cases hz : z ∈ S
    · simpa only [iteratedDeriv_zero] using
        (a.chainDelta ν).evenSide (h z hz) (lead z hz)
    · have e : iteratedDeriv (2*0) (a.delta ν) z ≠ 0 := by
        simpa using (fun x => hz (finite z x) : a.delta ν z ≠ 0)
      simpa only [iteratedDeriv_zero] using (a.chainDelta ν).evenSide
        (d:=0) (z:=z) (fun _ hk => by omega) e
  exact ⟨fun z hz => lt_of_le_of_ne (nn z) (fun e => hz (finite z e.symm)),lead⟩

theorem saturation {c : ℝ} (hc : 0 < c) {S : Finset ℝ} {d : ℝ → ℕ}
    (pos : ∀ z ∈ S, 0 < z) (hd : ∀ z ∈ S, 0 < d z)
    (size : ∑ z ∈ S, d z = n)
    (h : ∀ z ∈ S, ∀ k < 2*d z, iteratedDeriv k (a.excess c) z = 0) :
    (∀ z, 0 < z → z ∉ S → c < a.time z) ∧
    (∀ z ∈ S, a.time z = c ∧ iteratedDeriv (2*d z) a.time z ≠ 0) := by
  obtain ⟨ν,hν,rfl⟩ := frequency hc
  obtain ⟨outside,lead⟩ := a.deltaSaturation hν size
    (fun z hz => a.excessJets hν (pos z hz) (h z hz))
  constructor
  · intro z hz ne
    have p := outside z ne
    rw [a.deltaIdentity hν hz] at p
    have f := mul_pos (mul_pos hz (sq_pos_of_pos hν)) (a.transformPos a.hasSite z)
    have hp := pos_of_mul_pos_right p f.le
    rw [excess] at hp
    linarith only [hp]
  · intro z hz
    have degree : 0 < 2*d z := Nat.mul_pos (by decide) (hd z hz)
    constructor
    · have p := h z hz 0 degree
      rw [iteratedDeriv_zero,excess] at p
      linarith only [p]
    · intro contradiction
      have ext : ∀ k < 2*d z+1, iteratedDeriv k (a.excess (1/ν^2)) z = 0 := by
        intro k hk
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
        · unfold excess
          rw [iteratedDeriv_const_add degree,contradiction]
        · exact h z hz k lt
      exact lead z hz (a.excessJets hν (pos z hz) ext _ (Nat.lt_succ_self _))

#print axioms saturation
end Layout
end BrownianSpan

