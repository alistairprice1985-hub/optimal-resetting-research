import GapPoles

/-! Existence and positive weights for arbitrary strictly positive truncated
Hankel forms, including the signed sine integral. -/
noncomputable section
open Polynomial
namespace BrownianSpan

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {s : Finset ℝ} {m : ℕ}

theorem orthogonalExist (pos : strictForm L m) {n : ℕ} (hn : n ≤ m) :
    ∃ s : Finset ℝ, s.card = n ∧ orthogonal L s := by
  induction n with
  | zero =>
    exact ⟨∅,rfl,fun _ h => by simp at h⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨c,d,pd,ortho⟩ := stepOrtho h pos (by omega)
    obtain ⟨r,hr,zeros⟩ := extendRoots s c d pd
    have hd : (extend s c d).natDegree ≤ r.card := hr.symm ▸ extendDegree s c d
    obtain ⟨a,eq⟩ := baseFactor zeros hd
    have ne : extend s c d ≠ 0 := by
      rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · rw [h]
        simp [extend,base,X_sub_C_ne_zero]
      intro he
      have nz := mul_ne_zero (neg_ne_zero.mpr (pd x hx).ne') (selectorNe s x)
      rw [← extendAt hx c d,he,eval_zero] at nz
      contradiction
    have ha : a ≠ 0 := by intro e; simp [eq,e] at ne
    refine ⟨r,by omega,?_⟩
    intro Q hQ
    have ho := ortho Q (by omega)
    rw [eq,mul_assoc,formC] at ho
    exact (mul_eq_zero.mp ho).resolve_left ha

def quadratureWeight (L : ℝ[X] →ₗ[ℝ] ℝ) (s : Finset ℝ) (x : ℝ) : ℝ :=
  L (selector s x ^ 2) / (eval x (selector s x))^2

theorem quadratureWeightPos (pos : strictForm L m) (hs : s.card = m)
    {x : ℝ} (hx : x ∈ s) : 0 < quadratureWeight L s x := by
  have h := selectorNe s x
  have p := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  have d := selectorDegree hx
  have n : selector s x ≠ 0 := by intro e; rw [e,eval_zero] at h; contradiction
  exact div_pos (pos _ (by omega) n) (sq_pos_of_ne_zero h)

theorem quadratureExact (h : orthogonal L s) {P : ℝ[X]} (hd : P.natDegree < 2*s.card) :
    L P = ∑ x ∈ s, quadratureWeight L s x * eval x P := by
  let f := fun x => eval x P / (eval x (selector s x))^2
  let Q := ∑ x ∈ s, C (f x) * selector s x ^ 2
  have deg : Q.natDegree ≤ 2*(s.card-1) := by
    apply natDegree_sum_le_of_forall_le
    intro x hx
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (selectorDegree hx)))
  have eq : L (P-Q) = 0 := by
    apply h.vanish
    · exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hd (by omega))
    intro x hx
    dsimp only [Q]
    rw [eval_sub,eval_finset_sum,Finset.sum_eq_single_of_mem x hx]
    · rw [eval_C_mul,eval_pow,show f x * (eval x (selector s x))^2 = eval x P from
        div_mul_cancel₀ _ (pow_ne_zero _ (selectorNe s x)),sub_self]
    intro y _ ne
    rw [eval_C_mul,eval_pow,selectorZero hx ne]
    simp
  rw [map_sub] at eq
  rw [sub_eq_zero.mp eq]
  unfold Q
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [formC]
  unfold f quadratureWeight
  ring

theorem nodeBounds {a b : ℝ} (h : orthogonal L s) (pos : strictForm L m)
    (hs : s.card = m)
    (ray : ∀ P : ℝ[X], P.natDegree < m →
      a * L (P^2) ≤ L (X*P^2) ∧ L (X*P^2) ≤ b * L (P^2))
    {x : ℝ} (hx : x ∈ s) : a ≤ x ∧ x ≤ b := by
  let R := selector s x
  have n : R ≠ 0 := by
    intro e
    have h' : eval x R ≠ 0 := selectorNe s x
    simp [e] at h'
  have d : R.natDegree < m := by
    have t := selectorDegree hx
    have u := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
    dsimp [R]
    omega
  have pp := pos _ d n
  have e := h R (by omega)
  rw [baseAt hx, show selector s x = R from rfl, mul_assoc,←sq, sub_mul, map_sub, formC] at e
  have r := ray _ d
  rw [sub_eq_zero.mp e] at r
  exact ⟨(mul_le_mul_iff_left₀ pp).mp r.1,(mul_le_mul_iff_left₀ pp).mp r.2⟩

#print axioms orthogonalExist
#print axioms quadratureExact
#print axioms nodeBounds
end BrownianSpan
