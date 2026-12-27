import CoreIntegralRolle

/-! Uniqueness for homogeneous endpoint interpolation. The slow
coefficient is separated by repeatedly differentiating exp(x)U(x). -/
noncomputable section
open Set Real Polynomial
namespace BrownianSpan.Obstruction

variable {k : ℕ} {s b a B : ℝ} {P : ℝ[X]} {S : Finset ℝ}

theorem shiftedProbe (s b : ℝ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => exp t * probe s b P t)
      (exp x * probe s ((1-s)*b) (derivative P) x) x := by
  convert (Real.hasDerivAt_exp x).mul (probeDeriv b P s x) using 1
  simp only [probe,source,eval_sub]
  ring

theorem dropDegree (deg : P.natDegree < k+1) :
    derivative P = 0 ∨ (derivative P).natDegree < k := by
  by_cases h : P.natDegree = 0
  · exact .inl (derivative_of_natDegree_zero h)
  have p := natDegree_derivative_lt h
  exact .inr (by omega)

theorem zeroCoefficients (hs : s < 1) (deg : P = 0 ∨ P.natDegree < k)
    (zero : ∀ x, probe s b P x = 0) : b = 0 ∧ P = 0 := by
  suffices h : b = 0 by
    refine ⟨h, Polynomial.funext (fun t => ?_)⟩
    have z := zero t
    simp only [probe,source,h,zero_mul,add_zero] at z
    rw [eval_zero]
    exact (mul_eq_zero.mp z).resolve_left (exp_pos _).ne'
  induction k generalizing P b with
  | zero =>
    have e := deg.resolve_right (Nat.not_lt_zero _)
    simpa [probe,source,e] using zero 0
  | succ k ih =>
    have dp : P.natDegree < k+1 := deg.elim (by rintro rfl; simp) id
    have fzero : (fun t => exp t * probe s b P t) = (fun _ : ℝ => (0 : ℝ)) := by
      funext t
      rw [zero,mul_zero]
    have z (x : ℝ) : probe s ((1-s)*b) (derivative P) x = 0 := by
      have u := shiftedProbe s b P x
      rw [fzero] at u
      exact (mul_eq_zero.mp (u.unique (hasDerivAt_const x 0))).resolve_left (exp_pos _).ne'
    exact (mul_eq_zero.mp (ih (dropDegree dp) z)).resolve_left (sub_pos.mpr hs).ne'

/-- All value rows, plus the interior derivative rows, form a nonsingular system. -/
theorem homogeneous (hs : s < 1) (ab : a < B) (left : a ∈ S) (right : B ∈ S)
    (deg : P.natDegree < 2*S.card-3)
    (zero : ∀ t ∈ S, probe s b P t = 0)
    (inner : ∀ t ∈ S, t ≠ a → t ≠ B → probe s (s*b) (P-derivative P) t = 0) :
    b = 0 ∧ P = 0 := by
  let I := (S.erase a).erase B
  have sub : I ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have qi : I.card = S.card-2 := by
    have hb := Finset.mem_erase.mpr ⟨ab.ne',right⟩
    unfold I
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem left]
    omega
  let F := fun t => exp t*probe s b P t
  let G := probe s ((1-s)*b) (derivative P)
  have D (x : ℝ) : HasDerivAt F (exp x*G x) x := shiftedProbe s b P x
  have fz (x : ℝ) (hx : x ∈ S) : F x = 0 := by simp [F,zero x hx]
  have gz (t : ℝ) (ht : t ∈ I) : G t = 0 := by
    obtain ⟨nb,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨na,ht⟩ := Finset.mem_erase.mp ht
    have u := zero _ ht
    have v := inner t ht na nb
    simp only [G,probe,source,eval_sub] at u v ⊢
    linarith only [u,v]
  obtain ⟨T,sz,dis,rt⟩ := betweenRoots D fz
  have flat (x : ℝ) : G x = 0 := by
    by_contra m
    have dg := dropDegree (k:=2*S.card-4) (P:=P) (by omega)
    have bound := probeCount dg ⟨x,m⟩ (I ∪ T) (by
      intro t ht
      rcases Finset.mem_union.mp ht with i|u
      · exact gz _ i
      · exact (mul_eq_zero.mp (rt t u).1).resolve_left (exp_pos _).ne')
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left sub dis)] at bound
    omega
  have unif (x y : ℝ) (h : x < y) : F x = F y := by
    obtain ⟨t,_,eq⟩ := rise D h
    rw [flat,mul_zero,zero_mul] at eq
    exact (sub_eq_zero.mp eq).symm
  apply zeroCoefficients hs (.inr deg)
  intro t
  have hit : F t = 0 := by
    rcases lt_trichotomy t a with l|l|l
    · rw [unif t a l,fz a left]
    · rw [l,fz a left]
    · rw [←unif a t l,fz a left]
  exact (mul_eq_zero.mp hit).resolve_left (exp_pos _).ne'

#print axioms homogeneous
end BrownianSpan.Obstruction
