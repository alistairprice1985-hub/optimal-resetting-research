import GapAnnihilate
import GapSigns

/-! The tilted law has a unique global optimum at q=1. -/
noncomputable section
open Real Polynomial Set
namespace BrownianSpan
namespace Layout
variable {m : ℕ} (a : Layout m) {ν : ℝ} (hm : 0 < m) (hν : 0 < ν)
  (matchRule : a.tilt.Matches ν (2*m))
include hm hν matchRule

theorem partialPositive (k : ℕ) (s : Finset (Fin m)) (hs : m = s.card+k) :
    ∀ z ≠ 1, 0 < a.defect ν z ((a.sites s)^2) := by
  induction k generalizing s with
  | zero =>
    have e : s = Finset.univ := s.eq_univ_of_card (by simp; omega)
    rw [e]
    exact fun z _ => a.fullPositive hm hν z
  | succ k ih =>
    have ex : ∃ i, i ∉ s := by
      by_contra! he
      have e : s = Finset.univ := Finset.eq_univ_of_forall he
      rw [e,Finset.card_univ,Fintype.card_fin] at hs
      omega
    obtain ⟨i,hi⟩ := ex
    refine a.undoPair ν (a.x i) (a.defectZero ν matchRule ?_)
      (a.defectZero ν matchRule ?_) ?_
    · rw [natDegree_pow,a.sitesDegree]
      omega
    · have h : (C (a.x i) - X).natDegree ≤ 1 :=
        natDegree_sub_le _ _ |>.trans (by simp)
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_pow,a.sitesDegree]
      omega
    · rw [a.pairInsert hi]
      exact ih _ (by rw [Finset.card_insert_of_notMem hi]; omega)

theorem defectPositive (q : ℝ) (hq : q ≠ 1) :
    0 < a.defect ν q 1 := by
  simpa only [sites,Finset.prod_empty,one_pow] using
    a.partialPositive hm hν matchRule m ∅ (by simp) q hq

theorem optimum :
    a.time 1 = 1/ν^2 ∧ ∀ q : ℝ, 0 < q → q ≠ 1 → 1/ν^2 < a.time q := by
  constructor
  · have e := a.defectOne ν 1
    rw [a.defectZero ν matchRule (by simp;omega)] at e
    rw [time,div_eq_div_iff (mul_pos (sq_pos_of_pos zero_lt_one)
      (a.transformPos hm 1)).ne' (sq_pos_of_pos hν).ne']
    linarith only [e]
  · intro q hq ne
    have h := mul_pos hq (a.defectPositive hm hν matchRule q ne)
    rw [a.defectOne] at h
    rw [time,div_lt_div_iff₀ (sq_pos_of_pos hν) (mul_pos (sq_pos_of_pos hq)
      (a.transformPos hm q))]
    linarith only [h]

#print axioms optimum
end Layout
end BrownianSpan

