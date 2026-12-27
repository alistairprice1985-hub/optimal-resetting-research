import CoreSturm

/-! An explicit strict comparison of the two hard edges, valid at every m ≥ 11. -/
noncomputable section
open Polynomial Real Set
namespace BrownianSpan.Sturm

def W (n m : ℕ) (c t : ℝ) :=
  (Yp n (c*t)*c) * Y m t - Y n (c*t)*Yp m t

def Wp (n m : ℕ) (c t : ℝ) :=
  Ypp n (c*t)*c^2*Y m t - Y n (c*t)*Ypp m t

theorem fd (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun u => Y n (c*u)) (Yp n (c*t)*c) t := by
  simpa only [Function.comp_def, mul_one] using
    (yd n (c*t)).comp t ((hasDerivAt_id' t).const_mul c)

theorem fpd (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun u => Yp n (c*u)*c) (Ypp n (c*t)*c^2) t := by
  simpa only [Function.comp_def, mul_one, sq, mul_assoc] using
    ((ypd n (c*t)).comp t ((hasDerivAt_id' t).const_mul c)).mul_const c

theorem wd (n m : ℕ) (c t : ℝ) : HasDerivAt (W n m c) (Wp n m c t) t := by
  unfold W Wp
  convert ((fpd n c t).mul (yd m t)).sub ((fd n c t).mul (ypd m t)) using 1
  ring

theorem wronskian (n m : ℕ) (c t : ℝ) :
    t*Wp n m c t = ((c^2-1)*t/4 - (c*((n:ℝ)+1)-((m:ℝ)+1))) *
      (Y n (c*t)*Y m t) := by
  unfold Wp
  linear_combination c * Y m t * equation n (c*t) - Y n (c*t) * equation m t

theorem compare {n m : ℕ} {c a b : ℝ}
    (A : IsLeast (rootSet (lagOne n)) a) (B : IsLeast (rootSet (lagOne m)) b)
    (hp : 0 < b) (hc : 0 < c)
    (h : ∀ t ∈ Ioo 0 b, (c^2-1)*t/4 < c*((n:ℝ)+1)-((m:ℝ)+1)) :
    a < c*b := by
  by_contra! bad
  have wn : StrictAntiOn (W n m c) (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (wd n m c t).continuousAt)).continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(wd n m c t).deriv]
    apply lt_of_mul_lt_mul_left _ ht.1.le
    rw [mul_zero,wronskian]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (h t ht)) (mul_pos
      (yPos A (mul_pos hc ht.1) ((mul_lt_mul_of_pos_left ht.2 hc).trans_le bad))
      (yPos B ht.1 ht.2))
  have w0 : W n m c 0 = 0 := by simp [W,yz]
  have wb : W n m c b < 0 := (wn (left_mem_Icc.mpr hp.le)
    (right_mem_Icc.mpr hp.le) hp).trans_eq w0
  have fb : c*b < a := by
    refine lt_of_le_of_ne bad ?_
    intro e
    rw [W,e,yn (n:=n) (t:=a) A.1,yn (n:=m) (t:=b) B.1] at wb
    simp at wb
  have pos : ∀ t ∈ Icc (b/2) b, 0 < Y n (c*t) := by
    intro t ht
    exact yPos A (mul_pos hc ((half_pos hp).trans_le ht.1))
      ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans_lt fb)
  have dn := fun (t : ℝ) (ht : t ∈ Icc (b/2) b) =>
    (yd m t).div (fd n c t) (pos t ht).ne'
  have inc : StrictMonoOn (fun t => Y m t / Y n (c*t)) (Icc (b/2) b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (dn t ht).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Icc (b/2) b := Ioo_subset_Icc_self ht
    have wt : W n m c t < 0 := (wn (left_mem_Icc.mpr hp.le)
      ⟨((half_pos hp).trans ht.1).le,ht.2.le⟩ ((half_pos hp).trans ht.1)).trans_eq w0
    have d := (dn t ht').deriv
    change deriv (fun x => Y m x / Y n (c*x)) t = _ at d
    rw [d]
    apply div_pos _ (pow_pos (pos t ht') 2)
    unfold W at wt
    linarith only [wt]
  have e := inc (left_mem_Icc.mpr (half_lt_self hp).le)
    (right_mem_Icc.mpr (half_lt_self hp).le) (half_lt_self hp)
  simp only [yn (n:=m) (t:=b) B.1,zero_div] at e
  exact (not_lt.mpr (div_pos (yPos B (half_pos hp) (half_lt_self hp))
    (pos (b/2) (left_mem_Icc.mpr (half_lt_self hp).le))).le) e

theorem hardEdge {m : ℕ} (hm : 11 ≤ m) (e : Endpoints m) {a : ℝ}
    (A : IsLeast (rootSet (lagOne (m-1))) a) : a < (6/5)*e.ℓ := by
  apply compare A e.first e.firstPos (by norm_num)
  intro t ht
  have h : (11:ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  linarith only [h,ht.2,e.firstSmall (by omega : 2 ≤ m)]

#print axioms hardEdge
end BrownianSpan.Sturm
