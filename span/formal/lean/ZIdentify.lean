import ZUnicity

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

variable {s t : Finset ℝ} {p w : ℝ → ℝ} {a b η r : ℝ} {n : ℕ}

def atom (s : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) := if x ∈ s then p x else 0

theorem isolate (x q : ℝ) (L : List ℝ) (hs : ∀ i ∈ s, i ≠ x → i ∈ L) :
    kill L (F s p) q = atom s p x * factors L x * exp (-x*q) := by
  unfold F
  rw [killLap]
  unfold lap
  have gone (i : ℝ) (hi : i ∈ s) (ne : i ≠ x) :
      p i * factors L (id i) * exp (-id i*q) = 0 := by
    have b : factors L (id i) = 0 := zero_factors.mpr (hs i hi ne)
    rw [b,mul_zero,zero_mul]
  by_cases h : x ∈ s
  · rw [sum_eq_single_of_mem x h (by exact gone)]
    simp [atom,h]
  · rw [sum_eq_zero (fun i hi => gone i hi (by rintro rfl; contradiction))]
    simp [atom,h]

theorem eqWeights (pos : 0 < η)
    (h : Shared (miss η (F s p)) (miss η (F t w)) a b n)
    (sz : s.card + t.card ≤ n+1) (x : ℝ) :
    atom s p x = atom t w x := by
  by_cases h₀ : x ∈ s ∪ t
  · let L := ((s ∪ t).erase x).toList
    have len : L.length ≤ n := by
      simp only [L, Finset.length_toList, card_erase_of_mem h₀]
      have := card_union_le s t
      omega
    have nx : x ∉ L := by simp [L]
    have hx : factors L x ≠ 0 := mt zero_factors.mp nx
    have h1 (i : ℝ) (hi : i ∈ s) (ne : i ≠ x) : i ∈ L :=
      mem_toList.mpr (mem_erase.mpr ⟨ne,mem_union_left _ hi⟩)
    have h2 (i : ℝ) (hi : i ∈ t) (ne : i ≠ x) : i ∈ L :=
      mem_toList.mpr (mem_erase.mpr ⟨ne,mem_union_right _ hi⟩)


    have f := smoothF s p
    have g := smoothF t w
    have hr := sharedClusters f g h
    have hs : Smooth (combination η η (F s p) (F t w)) :=
      ((contDiff_const.mul f).sub (contDiff_const.mul g)).sub (contDiff_const.mul (f.mul g))
    obtain ⟨q,_,_,z⟩ := hr.roots hs L len
    rw [killComb _ f g, isolate _ _ _ h1, isolate _ _ _ h2, sub_self η,
      zero_mul, sub_zero, sub_eq_zero] at z
    exact mul_right_cancel₀ hx (mul_right_cancel₀ (exp_ne_zero _)
      (mul_left_cancel₀ pos.ne' z))
  · simp only [mem_union,not_or] at h₀
    simp [atom,h₀.1,h₀.2]

/-- Injectivity for the finite contact equations, including coalescences. -/
theorem identify (u : Law s p) (v : Law t w) (po : 0 < η) (pr : 0 < r)
    (h : Shared (miss η (F s p)) (miss r (F t w)) a b n) (ha : 0 < a)
    (sz : 2*s.card ≤ n+1) (tz : 2*t.card ≤ n+1) :
    η = r ∧ s = t ∧ ∀ x ∈ s, p x = w x := by
  have e : η = r := le_antisymm
    (not_lt.mp (fun o => noSmaller v u pr o h.swap ha tz))
    (not_lt.mp (fun o => noSmaller u v po o h ha sz))
  subst r
  have M := eqWeights po h (by omega)
  have st : s = t := by
    ext x
    specialize M x
    constructor
    · intro hs
      by_contra ht
      simp [atom,hs,ht] at M
      exact (u.prob x hs).ne' M
    · intro ht
      by_contra hs
      simp [atom,hs,ht] at M
      exact (v.prob x ht).ne M
  subst t
  refine ⟨rfl,rfl,?_⟩
  intro x hx
  simpa [atom,hx] using M x

#print axioms identify
end ResetSpanCheck

