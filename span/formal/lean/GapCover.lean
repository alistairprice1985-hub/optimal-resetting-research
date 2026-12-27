import GapParity

/-! An even isolated zero cannot separate regions of opposite sign. -/
noncomputable section
open Real Set Filter Topology
namespace BrownianSpan

theorem constantSide {f : ℝ → ℝ} {S : Finset ℝ}
    (pos : 0 < f 0) (finite : ∀ z, f z = 0 → z ∈ S)
    (side : ∀ z, (∀ᶠ y in 𝓝 z, 0 ≤ f y) ∨ (∀ᶠ y in 𝓝 z, f y ≤ 0)) :
    ∀ z, 0 ≤ f z := by
  intro z
  by_contra! neg
  let A := interior {y | 0 ≤ f y}
  let B := interior {y | f y ≤ 0}
  have cov : univ ⊆ A ∪ B := by
    intro y _
    rcases side y with hp|hn
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr hp)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr hn)
  have ha : (univ ∩ A).Nonempty := by
    rcases side 0 with hp|hn
    · exact ⟨0,mem_univ _,mem_interior_iff_mem_nhds.mpr hp⟩
    · exact (pos.not_ge hn.self_of_nhds).elim
  have hb : (univ ∩ B).Nonempty := by
    rcases side z with hp|hn
    · exact (neg.not_ge hp.self_of_nhds).elim
    · exact ⟨z,mem_univ _,mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨x,_,hx⟩ := isPreconnected_univ A B isOpen_interior isOpen_interior cov ha hb
  have hn : A ∩ B ∈ 𝓝 x := (isOpen_interior.inter isOpen_interior).mem_nhds hx
  obtain ⟨l,r,b,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨y,hy,ne⟩ := (Ioo_infinite (b.1.trans b.2)).exists_notMem_finset S
  have p : y ∈ {t | 0 ≤ f t} := interior_subset (sub hy).1
  have q : y ∈ {t | f t ≤ 0} := interior_subset (sub hy).2
  exact ne (finite y (le_antisymm q p))

theorem Chain.evenSide {f : ℕ → ℝ → ℝ} (h : Chain f) {d : ℕ} {z : ℝ}
    (zero : ∀ k < 2*d, f k z = 0) (ne : f (2*d) z ≠ 0) :
    (∀ᶠ y in 𝓝 z, 0 ≤ f 0 y) ∨ (∀ᶠ y in 𝓝 z, f 0 y ≤ 0) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · let g := fun k y => -f k y
    have hg : Chain g := fun k y => (h k y).neg
    have gz : ∀ k < 2*d, g k z = 0 := fun k hk => by rw [show g k z = -f k z by rfl,
      zero k hk,neg_zero]
    right
    filter_upwards [hg.evenLocal gz (neg_pos.mpr lt)] with y hy
    exact neg_nonneg.mp hy
  · exact Or.inl (h.evenLocal zero gt)

#print axioms constantSide
#print axioms Chain.evenSide
end BrownianSpan

