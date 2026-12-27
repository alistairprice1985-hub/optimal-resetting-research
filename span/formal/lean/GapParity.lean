import GapAtRate

/-!
An elementary parity test on real functions. A hierarchy of continuous
derivatives suffices, with no analyticity hypothesis.
-/
noncomputable section
open Real Set Filter Topology
namespace BrownianSpan

def Chain (f : ℕ → ℝ → ℝ) := ∀ (k : ℕ) (z : ℝ), HasDerivAt (f k) (f (k+1) z) z

namespace Chain
variable {f : ℕ → ℝ → ℝ} (h : Chain f)
include h

theorem rise (k : ℕ) {x y : ℝ} (xy : x < y) :
    ∃ t ∈ Ioo x y, f k y - f k x = f (k+1) t * (y-x) := by
  have c : Continuous (f k) := continuous_iff_continuousAt.mpr (fun z => (h k z).continuousAt)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ _ xy c.continuousOn (fun z _ => h k z)
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr xy).ne').mp eq).symm⟩

theorem pair {l z r : ℝ} (hz : z ∈ Ioo l r) (zero : f 0 z = 0) (one : f 1 z = 0)
    (pos : ∀ y ∈ Ioo l r, y ≠ z → 0 < f 2 y) :
    ∀ y ∈ Ioo l r, y ≠ z → 0 < f 0 y := by
  intro y hy ne
  rcases lt_or_gt_of_ne ne with hq|hq
  · obtain ⟨t,ht,eq⟩ := h.rise 0 hq
    obtain ⟨u,hu,fu⟩ := h.rise 1 ht.2
    rw [zero,zero_sub] at eq
    rw [one,zero_sub] at fu
    have hp := mul_pos (pos u ⟨hy.1.trans (ht.1.trans hu.1),hu.2.trans hz.2⟩ hu.2.ne)
      (sub_pos.mpr ht.2)
    rw [←fu] at hp
    have neg := mul_neg_of_neg_of_pos (neg_pos.mp hp) (sub_pos.mpr hq)
    rw [←eq] at neg
    exact neg_neg_iff_pos.mp neg
  · obtain ⟨t,ht,eq⟩ := h.rise 0 hq
    obtain ⟨u,hu,fu⟩ := h.rise 1 ht.1
    rw [zero,sub_zero] at eq
    rw [one,sub_zero] at fu
    have hp := mul_pos (pos u ⟨hz.1.trans hu.1,(hu.2.trans ht.2).trans hy.2⟩ hu.1.ne')
      (sub_pos.mpr ht.1)
    rw [←fu] at hp
    have gt := mul_pos hp (sub_pos.mpr hq)
    rw [←eq] at gt
    exact gt

theorem evenPos {l z r : ℝ} (hz : z ∈ Ioo l r)
    (d : ℕ) (zero : ∀ k < 2*d, f k z = 0)
    (pos : ∀ y ∈ Ioo l r, y ≠ z → 0 < f (2*d) y) :
    ∀ y ∈ Ioo l r, y ≠ z → 0 < f 0 y := by
  induction d generalizing f with
  | zero => simpa using pos
  | succ d ih =>
    apply h.pair hz (zero 0 (by omega)) (zero 1 (by omega))
    let g := fun k => f (2+k)
    have dg : Chain g := fun k x => h (2+k) x
    rw [show 2*(d+1)=2+(2*d) by omega] at pos
    exact ih dg (fun k hk => zero _ (by omega : 2+k < 2*(d+1))) pos

theorem evenLocal {z : ℝ} {d : ℕ} (zero : ∀ k < 2*d, f k z = 0)
    (pos : 0 < f (2*d) z) : ∀ᶠ y in 𝓝 z, 0 ≤ f 0 y := by
  have openPos : {y | 0 < f (2*d) y} ∈ 𝓝 z :=
    (h _ z).continuousAt (Ioi_mem_nhds pos)
  obtain ⟨l,r,hz,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp openPos
  have hp := h.evenPos hz d zero (fun _ hy _ => sub hy)
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  by_cases e : y=z
  · subst y
    by_cases p : d=0
    · simpa [p] using pos.le
    · exact (zero 0 (by omega)).ge
  exact (hp y hy e).le

#print axioms evenLocal
end Chain
end BrownianSpan

