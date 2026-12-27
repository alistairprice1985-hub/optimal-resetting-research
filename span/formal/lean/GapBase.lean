import GapGauss

/-!
Elementary algebra of positive quadrature, without spectral theory.
Functions of degree less than n are tested against n polynomial factors.
-/
noncomputable section
open Polynomial
namespace BrownianSpan

def base (s : Finset ℝ) : ℝ[X] := ∏ y ∈ s, (X-C y)

theorem baseZero {x : ℝ} {s : Finset ℝ} (hx : x ∈ s) : eval x (base s) = 0 := by
  rw [base,eval_prod]
  exact Finset.prod_eq_zero hx (by rw [eval_sub,eval_X,eval_C,sub_self])

theorem baseOff {x : ℝ} {s : Finset ℝ} (hx : x ∉ s) : eval x (base s) ≠ 0 := by
  rw [base,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro y hy
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (by intro h; exact hx (h.symm ▸ hy))

theorem baseDegree (s : Finset ℝ) : (base s).natDegree = s.card := by
  rw [base,natDegree_prod _ _ (fun x _ => X_sub_C_ne_zero x)]
  simp

theorem baseNe (s : Finset ℝ) : base s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun x _ => X_sub_C_ne_zero x)

theorem baseAt {x : ℝ} {s : Finset ℝ} (hx : x ∈ s) :
    base s = (X-C x) * selector s x :=
  (s.mul_prod_erase (fun y => X-C y) hx).symm

theorem baseDvd {s : Finset ℝ} {P : ℝ[X]} (h : ∀ x ∈ s, eval x P = 0) : base s ∣ P := by
  by_cases hp : P = 0
  · exact hp.symm ▸ dvd_zero _
  have sub : s.val ≤ P.roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro x hx
    exact (mem_roots hp).mpr (h x hx)
  exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).mpr sub

theorem baseFactor {s : Finset ℝ} {P : ℝ[X]} (h : ∀ x ∈ s, eval x P = 0)
    (deg : P.natDegree ≤ s.card) : ∃ a : ℝ, P = C a * base s := by
  obtain ⟨Q,eq⟩ := baseDvd h
  by_cases z : Q = 0
  · exact ⟨0,by simp [eq,z]⟩
  rw [eq,natDegree_mul (baseNe _) z,baseDegree] at deg
  have q : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,?_⟩
  rw [eq,mul_comm,←eq_C_of_natDegree_eq_zero q]

def orthogonal (L : ℝ[X] →ₗ[ℝ] ℝ) (s : Finset ℝ) : Prop :=
  ∀ Q : ℝ[X], Q.natDegree < s.card → L (base s * Q) = 0

def strictForm (L : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) : Prop :=
  ∀ P : ℝ[X], P.natDegree < m → P ≠ 0 → 0 < L (P^2)

theorem formC (L : ℝ[X] →ₗ[ℝ] ℝ) (a : ℝ) (P : ℝ[X]) :
    L (C a * P) = a * L P := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {s : Finset ℝ}

theorem orthogonal.vanish (h : orthogonal L s) {P : ℝ[X]}
    (hd : P.natDegree < 2*s.card) (z : ∀ x ∈ s, eval x P = 0) : L P = 0 := by
  obtain ⟨Q,e⟩ := baseDvd z
  by_cases hz : Q = 0
  · simp [e,hz]
  rw [e,natDegree_mul (baseNe _) hz, baseDegree] at hd
  rw [e]
  apply h
  omega

theorem orthogonal.selector (h : orthogonal L s) {x : ℝ} (hx : x ∈ s) :
    L (base s * BrownianSpan.selector s x) = 0 := by
  apply h
  have := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  exact lt_of_le_of_lt (selectorDegree hx) (by omega)

theorem orthogonal.cross (h : orthogonal L s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (ne : y ≠ x) : L (BrownianSpan.selector s y * BrownianSpan.selector s x) = 0 := by
  have n := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  have dp := selectorDegree hx
  have dq := selectorDegree hy
  apply h.vanish (lt_of_le_of_lt natDegree_mul_le (by omega))
  intro t ht
  rw [eval_mul]
  by_cases e : x = t
  · subst t
    rw [selectorZero hx ne,zero_mul]
  rw [selectorZero ht e,mul_zero]

theorem spanBase {P : ℝ[X]} (hd : P.natDegree ≤ s.card) :
    ∃ (a : ℝ) (v : ℝ → ℝ),
      P = C a * base s + ∑ x ∈ s, C (v x) * selector s x := by
  let v := fun x => eval x P / eval x (selector s x)
  let I := ∑ x ∈ s, C (v x) * selector s x
  have hi : ∀ x ∈ s, eval x I = eval x P := by
    intro x hx
    dsimp only [I]
    rw [eval_finset_sum,Finset.sum_eq_single_of_mem x hx]
    · exact eval_C_mul.trans (div_mul_cancel₀ _ (selectorNe s x))
    intro y _ hne
    rw [eval_C_mul,selectorZero hx hne,mul_zero]
  have deg : I.natDegree ≤ s.card := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro x hx
    exact (natDegree_C_mul_le _ _).trans ((selectorDegree hx).trans (Nat.sub_le _ _))
  obtain ⟨a,eq⟩ := baseFactor (s:=s) (P:=P-I)
    (fun x hx => by rw [eval_sub,hi x hx,sub_self])
    ((natDegree_sub_le _ _).trans (max_le hd deg))
  exact ⟨a,v,sub_eq_iff_eq_add.mp eq⟩

#print axioms spanBase
end BrownianSpan
