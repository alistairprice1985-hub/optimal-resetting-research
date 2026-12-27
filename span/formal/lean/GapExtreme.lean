import GapFamily
import GapRatio

/-! Simultaneous extrema and the exact finite Laguerre comparison for all m ≥ 2. -/
noncomputable section
open Set Polynomial Real
namespace BrownianSpan

private theorem prodPos {x : ℝ} {s : Finset ℝ} (hs : ∀ y ∈ s, y < x) :
    0 < eval x (∏ y ∈ s, (X-C y)) ∧
    0 ≤ eval x (derivative (∏ y ∈ s, (X-C y))) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert y s hy ih =>
    have ha : 0 < x-y := sub_pos.mpr (hs y (Finset.mem_insert_self _ _))
    obtain ⟨hc,hd⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    rw [Finset.prod_insert hy, derivative_mul]
    simp only [map_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_mul, eval_sub, eval_X, eval_C, eval_add]
    exact ⟨mul_pos ha hc, add_nonneg hc.le (mul_nonneg ha.le hd)⟩

private theorem criticalLeft {P : ℝ[X]} {v b a : ℝ} {s : Finset ℝ}
    (hr : ∀ i ∈ s, i < v) (ha : a ≠ 0)
    (fac : P = (X-C v) * (C a * (∏ i ∈ s, (X-C i))))
    (crit : eval b (derivative P) = 0) : b < v := by
  by_contra! h
  obtain ⟨p,q⟩ := prodPos (show ∀ i ∈ s, i < b from fun i hi => (hr i hi).trans_le h)
  have c := add_pos_of_pos_of_nonneg p (mul_nonneg (sub_nonneg.mpr h) q)
  rw [fac,derivative_mul,derivative_mul (f:=C a)] at crit
  simp only [map_sub, derivative_X, derivative_C, sub_zero, one_mul, zero_mul, zero_add,
      eval_add, eval_mul, eval_X, eval_sub, eval_C] at crit
  apply (mul_ne_zero ha c.ne')
  linarith only [crit]

def rootSet (p : ℝ[X]) : Set ℝ := {x | eval x p = 0}

theorem largestGap {m : ℕ} {v b : ℝ}
    (hv : IsGreatest (rootSet (lag (m+1))) v)
    (hb : IsGreatest (rootSet (lagOne m)) b) :
    1 < v-b := by
  classical
  obtain ⟨s,_,sp,se,fac⟩ := exactRoots (lagData (m+1)).1 (lagData (m+1)).2.1 (lagNe _)
  have mv := (se v).mpr hv.1
  have hp := sp v mv
  have hs : ∀ x ∈ s.erase v, x < v := by
    intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (hv.2 ((se x).mp mem)) ne
  have dc : eval b (derivative (lag (m+1))) = 0 := by
    rw [lag_deriv, eval_mul, show eval b (lagOne m) = 0 from hb.1, mul_zero]
  have nz := leadingCoeff_ne_zero.mpr (lagNe (m+1))
  rw [← Finset.mul_prod_erase s _ mv, mul_left_comm] at fac
  have bx := criticalLeft hs nz fac dc
  have hxs : ∀ x ∈ s.erase v, x < b := by
    intro x hx
    have he := (se x).mp (Finset.mem_erase.mp hx).2
    have hct : Continuous (fun t : ℝ => eval t (lag (m+1))) :=
      continuous_iff_continuousAt.mpr (fun t => ((lag (m+1)).hasDerivAt t).continuousAt)
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_zero (hs x hx) hct.continuousOn
      (he.trans (show eval v (lag (m+1)) = 0 from hv.1).symm)
      (fun t _ => (lag (m+1)).hasDerivAt t)
    have yh : eval y (lagOne m) = 0 := by
      rw [lag_deriv,eval_mul,eval_neg,eval_add,eval_natCast,eval_one] at hy'
      have : (0:ℝ) < (m:ℝ)+1 := by positivity
      exact (mul_eq_zero.mp hy').resolve_left (neg_ne_zero.mpr this.ne')
    exact hy.1.trans_le (hb.2 yh)
  exact lagGap hp bx (r := id) hxs nz fac hb.1


/-- The four classical extreme zeros needed for the comparison. -/
structure Endpoints (m : ℕ) where
  ℓ : ℝ
  u : ℝ
  b : ℝ
  v : ℝ
  first : IsLeast (rootSet (lagOne (m+1))) ℓ
  right : IsGreatest (rootSet (lagOne (m+1))) u
  old : IsGreatest (rootSet (lagOne m)) b
  last : IsGreatest (rootSet (lag (m+1))) v

private theorem extremeExist {p : ℝ[X]} {n : ℕ} (hn : 0 < n)
    (h : PosRoots p n ∧ p.natDegree ≤ n ∧ 0 < eval 0 p) :
    ∃ x y, IsLeast (rootSet p) x ∧ IsGreatest (rootSet p) y := by
  have non : p ≠ 0 := by
    intro e
    have h₀ := h.2.2
    simp [e] at h₀
  obtain ⟨s, hs, _, se, _⟩ := exactRoots h.1 h.2.1 non
  have ns := Finset.card_pos.mp (hs.symm ▸ hn : 0 < s.card)
  refine ⟨s.min' ns, s.max' ns, ⟨(se _).mp (s.min'_mem ns),?_⟩,⟨(se _).mp (s.max'_mem ns),?_⟩⟩
  · intro x hx
    exact s.min'_le _ ((se _).mpr hx)
  · intro x hx
    exact s.le_max' _ ((se _).mpr hx)

theorem endpointsExist (m : ℕ) (hm : 2 ≤ m) : Nonempty (Endpoints m) := by
  obtain ⟨ℓ,u,first,right⟩ := extremeExist (Nat.succ_pos _) (lagOneData (m+1))
  obtain ⟨_,b,_,old⟩ := extremeExist (by omega : 0 < m) (lagOneData m)
  obtain ⟨_,v,_,last⟩ := extremeExist (Nat.succ_pos _) (lagData (m+1))
  exact ⟨⟨ℓ,u,b,v,first,right,old,last⟩⟩

private theorem rootPos {p : ℝ[X]} {n : ℕ} {x : ℝ}
    (h : PosRoots p n ∧ p.natDegree ≤ n ∧ 0 < eval 0 p)
    (zero : eval x p = 0) : 0 < x := by
  have non : p ≠ 0 := by
    intro e
    have h₀ := h.2.2
    simp [e] at h₀
  obtain ⟨_, _, sp, se, _⟩ := exactRoots h.1 h.2.1 non
  exact sp _ ((se _).mpr zero)

namespace Endpoints
variable {m : ℕ} (e : Endpoints m)

theorem firstPos : 0 < e.ℓ := rootPos (lagOneData _) e.first.1
theorem oldPos : 0 < e.b := rootPos (lagOneData _) e.old.1
theorem ordered : e.ℓ ≤ e.u := e.first.2 e.right.1
theorem firstSmall (hm : 2 ≤ m) : e.ℓ < 1 := by
  obtain ⟨t,ht,h⟩ := lagOneSmall (by omega : 3 ≤ m+1)
  exact (e.first.2 h).trans_lt ht.2
theorem oldBound (hm : 2 ≤ m) : e.b < 4*(m:ℝ) := lagOneBoundPrev hm e.old.1
theorem lastBound (hm : 2 ≤ m) : e.v < 4*(m:ℝ) := lagBound hm e.last.1
theorem rightBound (hm : 2 ≤ m) : e.u < 4*(m:ℝ) := lagOneBound hm e.right.1
theorem gap : 1 < e.v-e.b := largestGap e.last e.old
theorem compare (hm : 2 ≤ m) : e.b / (e.ℓ*(1-tiltBound m*e.ℓ/π)) < e.v/e.ℓ :=
  ratio hm e.firstPos (e.firstSmall hm).le (e.lastBound hm).le e.gap

end Endpoints

theorem finiteLaguerre (m : ℕ) (hm : 2 ≤ m) :
    ∃ e : Endpoints m, 0 < e.ℓ ∧ e.ℓ < 1 ∧ e.ℓ ≤ e.u ∧ e.u < 4*(m:ℝ) ∧
      0 < e.b ∧ e.b < 4*(m:ℝ) ∧ e.v < 4*(m:ℝ) ∧ 1 < e.v-e.b ∧
      e.b / (e.ℓ*(1-tiltBound m*e.ℓ/π)) < e.v/e.ℓ := by
  obtain ⟨e⟩ := endpointsExist m hm
  exact ⟨e,e.firstPos,e.firstSmall hm,e.ordered,e.rightBound hm,e.oldPos,
    e.oldBound hm,e.lastBound hm,e.gap,e.compare hm⟩

#print axioms finiteLaguerre
end BrownianSpan
