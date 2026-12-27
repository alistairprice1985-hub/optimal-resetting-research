import ZExpo

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

structure Law (s : Finset ℝ) (p : ℝ → ℝ) : Prop where
  positive : ∀ i ∈ s, 0 < i
  prob : ∀ i ∈ s, 0 < p i
  total : ∑ i ∈ s, p i = 1

variable {s t : Finset ℝ} {p w : ℝ → ℝ} {a b η r : ℝ} {n : ℕ}

theorem Law.ne (u : Law s p) : s.Nonempty := by
  by_contra h
  simpa [Finset.not_nonempty_iff_eq_empty.mp h] using u.total

theorem Law.atZero (u : Law s p) : F s p 0 = 1 := by
  simpa [F,lap] using u.total

theorem killProduct (u : Law s p) (v : Law t w) (q : ℝ) :
    0 < kill (s.toList++s.toList) (F s p * F t w) q := by
  obtain ⟨y,hy⟩ := v.ne
  let x := s.max' u.ne
  have hx : x ∈ s := s.max'_mem _
  rw [productLap]
  apply kill_pos_sq _ _ _ _ _ (x,y) (mem_product.mpr ⟨hx,hy⟩)
  · exact mul_pos (u.prob x hx) (v.prob y hy)
  · intro h
    have hxy : x+y ∈ s := mem_toList.mp h
    exact (not_le.mpr (lt_add_of_pos_right x (v.positive y hy))) (s.le_max' (x+y) hxy)
  · intro i hi
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact (mul_pos (u.prob i.1 hx) (v.prob i.2 hy)).le

def miss (c : ℝ) (f : ℝ → ℝ) (q : ℝ) := (c + q^2)*f q - c

theorem smoothMiss {f : ℝ → ℝ} (hf : Smooth f) (c : ℝ) : Smooth (miss c f) :=
  ((contDiff_const.add (contDiff_id.pow 2)).mul hf).sub contDiff_const


/-- Both residuals vanish at the same inputs through the given orders.
The index is the total number of conditions less one. -/
inductive Shared (f g : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop
  | pt {x : ℝ} {n : ℕ} (hf : Van f x n) (hg : Van g x n) : Shared f g x x n
  | join {a b c d : ℝ} {k l : ℕ} (L : Shared f g a b k)
      (gap : b < c) (R : Shared f g c d l) : Shared f g a d (k+l+1)

variable {f g : ℝ → ℝ}

theorem Shared.swap (h : Shared f g a b n) : Shared g f a b n := by
  induction h with
  | pt x y => exact .pt y x
  | join _ e _ l r => exact .join l e r

theorem Shared.transfer (h : Shared f g a b n) {z : ℝ → ℝ}
    (T : ∀ x k, Van f x k → Van g x k → Van z x k) : Cluster z a b n := by
  induction h with
  | pt x y => exact .pt (T _ _ x y)
  | join _ e _ l r => exact .join l e r

def combination (r η : ℝ) (f g : ℝ → ℝ) :=
  ((fun q => r*f q) - (fun q => η*g q)) - (fun q => (r-η)*(f*g) q)

theorem sharedClusters (hf : Smooth f) (hg : Smooth g)
    (h : Shared (miss η f) (miss r g) a b n) :
    Cluster (combination r η f g) a b n := by
  have eq : combination r η f g = g * miss η f - f * miss r g := by
    funext z
    simp only [combination,miss,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [eq]
  apply h.transfer
  intro x k H J
  exact (H.mul (smoothMiss hf η) hg).sub (J.mul (smoothMiss hg r) hf)
    (hg.mul (smoothMiss hf η)) (hf.mul (smoothMiss hg r))

theorem killComb (L : List ℝ) (hf : Smooth f) (hg : Smooth g) (r η q : ℝ) :
    kill L (combination r η f g) q = r*kill L f q - η*kill L g q -
      (r-η)*kill L (f*g) q := by
  let A := fun x => r * f x
  let B := fun x => η * g x
  let D := fun x => (r-η) * (f*g) x
  have cA : Smooth A := contDiff_const.mul hf
  have cB : Smooth B := contDiff_const.mul hg
  have cD : Smooth D := contDiff_const.mul (hf.mul hg)
  have cAB : Smooth (A-B) := cA.sub cB
  change kill L ((A-B)-D) q = _
  rw [kill_sub L cAB cD,kill_sub L cA cB]
  unfold A B D
  rw [kill_smul _ hf,kill_smul _ hg,kill_smul _ (show Smooth (f*g) from hf.mul hg)]
  rfl

/-- The common jet data and normalization forbid a smaller positive
scale for the law with at most half as many sites as jet conditions. -/
theorem noSmaller (u : Law s p) (v : Law t w) (pos : 0 < η) (hr : η < r)
    (h : Shared (miss η (F s p)) (miss r (F t w)) a b n) (ha : 0 < a)
    (sz : 2*s.card ≤ n+1) : False := by
  have hf := smoothF s p
  have hg := smoothF t w
  have h₀ : Van (combination r η (F s p) (F t w)) 0 0 := by
    intro j hj
    have : j = 0 := by omega
    simp only [this,iteratedDeriv_zero,combination,Pi.sub_apply,Pi.mul_apply,u.atZero,v.atZero]
    ring
  have rs := Cluster.join (.pt h₀) ha (sharedClusters hf hg h)
  have hs : Smooth (combination r η (F s p) (F t w)) :=
    (((contDiff_const.mul hf).sub (contDiff_const.mul hg))).sub (contDiff_const.mul (hf.mul hg))
  let L := s.toList
  have len : (L++L).length ≤ 0+n+1 := by simp [L]; omega
  obtain ⟨q,_,_,z⟩ := rs.roots hs (L++L) len
  rw [killComb _ hf hg] at z
  simp only [L, vanishF,mul_zero] at z
  have left := mul_nonneg pos.le (weakF s.toList t w v.prob q)
  have right := mul_pos (sub_pos.mpr hr) (killProduct u v q)
  linarith

