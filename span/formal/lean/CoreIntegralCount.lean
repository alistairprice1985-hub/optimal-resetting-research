import CoreIntegralProbe

/-! A distinct-zero estimate for the endpoint test space. -/
noncomputable section
open Real Set Polynomial
namespace BrownianSpan.Obstruction

def AtMost (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ T : Finset ℝ, (∀ x ∈ T, f x = 0) → T.card ≤ k

theorem AtMost.all {f : ℝ → ℝ} {k : ℕ} (bound : AtMost k f)
    {T : Finset ℝ} (enough : k ≤ T.card) (zero : ∀ x ∈ T, f x = 0)
    {x : ℝ} (hx : f x = 0) : x ∈ T := by
  by_contra h
  have hs := bound (insert x T) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    · exact zero y hy)
  rw [Finset.card_insert_of_notMem h] at hs
  omega

theorem probeCount {s b : ℝ} {P : ℝ[X]} {k : ℕ} (deg : P=0 ∨ P.natDegree < k)
    (nz : ∃ t, probe s b P t ≠ 0) : AtMost k (probe s b P) := by
  induction k generalizing P b with
  | zero =>
    have e : P = 0 := deg.resolve_right (Nat.not_lt_zero _)
    subst P
    obtain ⟨t,h⟩ := nz
    have m : b ≠ 0 := by intro z; simp [probe,source,z] at h
    intro T z
    suffices T = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have h' := z x hx
    simp [probe,source,m,Real.exp_ne_zero] at h'
  | succ k ih =>
    intro T z
    by_contra! many
    let f := fun x => exp x * probe s b P x
    let g := probe s ((1-s)*b) (derivative P)
    have D (x : ℝ) : HasDerivAt f (exp x * g x) x := by
      convert (Real.hasDerivAt_exp x).mul (probeDeriv b P s x) using 1
      simp only [probe,source,g,eval_sub]
      ring
    have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (D x).continuousAt
    have v (x : ℝ) (hx : x ∈ T) : f x = 0 := by simp [f,z x hx]
    have diff : ∃ x, g x ≠ 0 := by
      by_contra! flat
      have unif (x y : ℝ) (h : x < y) : f x = f y := by
        obtain ⟨w,_,e⟩ := exists_hasDerivAt_eq_slope f (fun t => exp t*g t) h
          c.continuousOn (fun t _ => D t)
        rw [flat,mul_zero] at e
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr h).ne')).symm
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      obtain ⟨y,hy⟩ := nz
      have uy : f y = 0 := by
        rcases lt_trichotomy x y with h|h|h
        · rw [←unif x y h,v x hx]
        · rw [←h,v x hx]
        · rw [unif y x h,v x hx]
      exact hy ((mul_eq_zero.mp uy).resolve_left (exp_pos _).ne')
    have hdeg : derivative P = 0 ∨ (derivative P).natDegree < k := by
      by_cases h : P.natDegree = 0
      · exact .inl (derivative_of_natDegree_zero h)
      have l := deg.resolve_left (by rintro rfl; simp at h)
      have p := natDegree_derivative_lt h
      exact .inr (by omega)
    have bound := ih hdeg diff
    have cross : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ t ∈ Ioo x y, g t = 0 := by
      intro x hx y hy h
      obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_zero (f':=fun t => exp t*g t)
        h c.continuousOn ((v x hx).trans (v y hy).symm) (fun t _ => D t)
      exact ⟨t,ht,(mul_eq_zero.mp e).resolve_left (exp_pos _).ne'⟩
    obtain ⟨S,size,_,roots,_⟩ := interlaceSet T _ cross
    have w := bound S roots
    omega

#print axioms probeCount
end BrownianSpan.Obstruction
