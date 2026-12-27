import GapInterlace

/-! One weighted derivative loses at most one from the full sum of orders. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout
variable {n : ℕ} (a : Layout n) (ν : ℝ)

def Zeros (P : ℝ[X]) (S : Finset ℝ) (d : ℝ → ℕ) :=
  ∀ z ∈ S, ∀ k < d z, a.defect ν z (X^k*P) = 0

theorem peel {P : ℝ[X]} {S : Finset ℝ} {d : ℝ → ℕ}
    (h : a.Zeros ν P S d) (r : ℝ) :
    ∃ (U : Finset ℝ) (e : ℝ → ℕ),
      (∑ z ∈ S, d z) ≤ (∑ z ∈ U, e z)+1 ∧ a.Zeros ν ((C r-X)*P) U e := by
  classical
  let V := S.filter (fun z => d z ≠ 0)
  have mv (z : ℝ) (hz : z ∈ V) : z ∈ S ∧ d z ≠ 0 := Finset.mem_filter.mp hz
  have zero : ∀ z ∈ V, a.defect ν z P = 0 := by
    intro z hz
    have h₀ := h z (mv z hz).1 0 (Nat.pos_of_ne_zero (mv z hz).2)
    simpa only [pow_zero,one_mul] using h₀
  obtain ⟨T,size,dis,tt⟩ := a.rolleSet ν r zero
  let e := fun z => if z ∈ T then 1 else d z - 1
  have et (z : ℝ) (hz : z ∈ T) : e z = 1 := if_pos hz
  have ev (z : ℝ) (hz : z ∈ V) : e z = d z-1 := if_neg (Finset.disjoint_left.mp dis hz)
  refine ⟨V ∪ T,e,?_,?_⟩
  · have st : ∑ z ∈ T, e z = T.card := by
      rw [Finset.sum_congr rfl et]
      simp
    have sv : ∑ z ∈ S, d z = (∑ z ∈ V, e z)+V.card := by
      calc
        _ = ∑ z ∈ V, d z := (Finset.sum_filter_ne_zero _).symm
        _ = ∑ z ∈ V, (e z+1) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [ev z hz]
          have := (mv z hz).2
          omega
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [sv,Finset.sum_union dis,st]
    omega
  · intro z hz k hk
    rcases Finset.mem_union.mp hz with hv|ht
    · rw [ev z hv] at hk
      have hs := (mv z hv).1
      rw [show X^k*((C r-X)*P) = C r*(X^k*P) - X^(k+1)*P by ring,
          map_sub,formC,h z hs k (by omega),h z hs (k+1) (by omega),mul_zero,sub_zero]
    · rw [et z ht] at hk
      rw [show k = 0 by omega,pow_zero,one_mul]
      exact tt z ht

#print axioms peel
end Layout
end BrownianSpan

