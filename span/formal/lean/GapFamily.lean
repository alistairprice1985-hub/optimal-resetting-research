import GapNodes

/-! Distinct positive roots and the hard endpoint below one. -/
noncomputable section
open Polynomial Set
namespace BrownianSpan

theorem lagOneNext (n : ℕ) : lagOne (n+1) = nextLag (lagOne n) (n+1) := by
  rw [lagOneStep (n+1), lag_deriv, lagStep n, nextLag, lagOneStep n, map_sub, Nat.cast_succ]
  linear_combination lag_ode n

private theorem nextDegree (p : ℝ[X]) (k : ℕ) :
    (nextLag p k).natDegree ≤ p.natDegree + 1 := by
  have a : ((k:ℝ[X])+1-X).natDegree ≤ 1 := by
    apply le_trans (natDegree_sub_le _ _)
    refine max_le ?_ (le_of_eq natDegree_X)
    apply le_trans (natDegree_add_le _ _)
    simp
  unfold nextLag
  apply le_trans (natDegree_add_le _ _)
  refine max_le ?_ ?_
  · apply le_trans Polynomial.natDegree_mul_le
    omega
  · apply le_trans Polynomial.natDegree_mul_le
    have := natDegree_derivative_le p
    rw [natDegree_X]
    omega

theorem familyData {P : ℕ → ℝ[X]} {d : ℕ}
    (hp : P 0 = 1) (step : ∀ n, P (n+1) = nextLag (P n) (n+d)) (n : ℕ) :
    PosRoots (P n) n ∧ (P n).natDegree ≤ n ∧ 0 < eval 0 (P n) := by
  induction n with
  | zero =>
    rw [hp]
    exact ⟨⟨∅,rfl,by simp⟩,by simp,by simp⟩
  | succ n ih =>
    rw [step]
    refine ⟨posNext ih.1 _,(nextDegree _ _).trans (Nat.add_le_add_right ih.2.1 _),?_⟩
    have h := ih.2.2
    simp only [nextLag, eval_add, eval_sub, eval_mul, eval_natCast, eval_one, eval_X,
      sub_zero, zero_mul, add_zero]
    positivity

theorem lagData (n : ℕ) :
    PosRoots (lag n) n ∧ (lag n).natDegree ≤ n ∧ 0 < eval 0 (lag n) :=
  familyData (P:=lag) (d:=0) rfl (fun _ => rfl) n

theorem lagOneData (n : ℕ) :
    PosRoots (lagOne n) n ∧ (lagOne n).natDegree ≤ n ∧ 0 < eval 0 (lagOne n) :=
  familyData (P:=lagOne) (d:=1) (by simp [lagOne,lag]) lagOneNext n

theorem lagNe (n : ℕ) : lag n ≠ 0 := by
  intro h
  have hp := (lagData n).2.2
  simp [h] at hp

theorem lagOneNe (n : ℕ) : lagOne n ≠ 0 := by
  intro h
  have hp := (lagOneData n).2.2
  simp [h] at hp

private theorem evalThird : eval 1 (lagOne 3) = -1 := by
  have h₀ : lagOne 0 = 1 := by simp [lagOne, lag]
  have h₁ : lagOne 1 = 2-X := by simp [lagOne, lag]; ring
  rw [lagOneTwo 1, lagOneTwo 0, h₀,h₁]
  norm_num

theorem lagOneSmall {n : ℕ} (hn : 3 ≤ n) :
    ∃ t ∈ Ioo (0:ℝ) 1, eval t (lagOne n) = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have z := (lagOneData 3).2.2
    have h : Continuous (fun t : ℝ => eval t (lagOne 3)) :=
      continuous_iff_continuousAt.mpr (fun t => ((lagOne 3).hasDerivAt t).continuousAt)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) h.continuousOn
      (show (0:ℝ) ∈ Icc (eval 1 (lagOne 3)) (eval 0 (lagOne 3)) by
        exact ⟨by rw [evalThird]; norm_num, z.le⟩)
    change eval t (lagOne 3) = 0 at ht'
    refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩,ht'⟩
    · intro he
      rw [←he] at ht'
      exact z.ne' ht'
    · intro he
      rw [he,evalThird] at ht'
      norm_num at ht'
  | succ n _ ih =>
    obtain ⟨t, ht, hv⟩ := ih
    obtain ⟨u,hu,hu'⟩ := interRoot _ (n+1) (Or.inl rfl) hv (le_refl (0:ℝ)) ht.1
    exact ⟨u,⟨hu.1,hu.2.trans ht.2⟩,by rw [lagOneNext]; exact hu'⟩

#print axioms lagData
#print axioms lagOneData
#print axioms lagOneSmall
end BrownianSpan
