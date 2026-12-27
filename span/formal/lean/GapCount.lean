import GapPeel
import GapScale

/-! A finite zero count for arbitrary real locations and orders. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout

variable {n : ℕ} (a : Layout n) {ν : ℝ} (hν : 0 < ν)
include hν

theorem remainingCount (k : ℕ) (s : Finset (Fin n)) (hs : n = s.card + k)
    {S : Finset ℝ} {d : ℝ → ℕ} (h : a.Zeros ν ((a.sites s)^2) S d) :
    ∑ z ∈ S, d z ≤ 2*k := by
  induction k generalizing s S d with
  | zero =>
    have e : s = Finset.univ := s.eq_univ_of_card (by simp; omega)
    rw [e] at h
    rw [Finset.sum_eq_zero]
    · simp
    intro z hz
    by_contra hn
    have w := h z hz 0 (Nat.pos_of_ne_zero hn)
    rw [pow_zero,one_mul] at w
    exact (a.fullPositive a.hasSite hν z).ne' w
  | succ k ih =>
    have ex : ∃ i, i ∉ s := by
      by_contra! he
      have e : s = Finset.univ := Finset.eq_univ_of_forall he
      rw [e,Finset.card_univ,Fintype.card_fin] at hs
      omega
    obtain ⟨i,hi⟩ := ex
    obtain ⟨T,f,b,u⟩ := a.peel ν h (a.x i)
    obtain ⟨U,g,c,v⟩ := a.peel ν u (a.x i)
    rw [a.pairInsert hi] at v
    have d₀ := ih _ (by rw [Finset.card_insert_of_notMem hi]; omega) v
    omega

theorem zeroCount {S : Finset ℝ} {d : ℝ → ℕ} (h : a.Zeros ν 1 S d) :
    ∑ z ∈ S, d z ≤ 2*n := by
  refine a.remainingCount hν n ∅ (by simp) ?_
  simpa only [sites,Finset.prod_empty,one_pow] using h

theorem deltaCount {S : Finset ℝ} {d : ℝ → ℕ}
    (h : ∀ z ∈ S, ∀ k < d z, iteratedDeriv k (a.delta ν) z = 0) :
    ∑ z ∈ S, d z ≤ 2*n := by
  apply a.zeroCount hν
  intro z hz k hk
  have e := h z hz k hk
  simp only [deltaDeriv] at e
  rw [mul_one]
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms deltaCount
end Layout
end BrownianSpan

