import GapRolle

/-! Construction of every real node and factorization from weighted Rolle. -/
noncomputable section
open Set Polynomial
namespace BrownianSpan

def PosRoots (p : ℝ[X]) (n : ℕ) : Prop :=
  ∃ s : Finset ℝ, s.card = n ∧ ∀ x ∈ s, 0 < x ∧ eval x p = 0

theorem posNext {p : ℝ[X]} {n : ℕ} (h : PosRoots p n) (k : ℕ) :
    PosRoots (nextLag p k) (n+1) := by
  classical
  obtain ⟨s, hs, he⟩ := h
  let t := insert (0 : ℝ) s
  have hz : (0:ℝ) ∈ t := Finset.mem_insert_self _ _
  have ht : ∀ x ∈ t, 0 ≤ x ∧ (x = 0 ∨ eval x p = 0) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, Or.inl rfl⟩
    exact ⟨(he x hx).1.le, Or.inr (he x hx).2⟩
  have next : ∀ x ∈ s, ∃ c, 0 < c ∧ c < x ∧ eval c (nextLag p k) = 0 ∧
      ∀ y ∈ s, y < x → y < c := by
    intro x hx
    let q := t.filter (fun y => y < x)
    have hq : q.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hz,(he x hx).1⟩⟩
    have hmax := Finset.mem_filter.mp (q.max'_mem hq)
    obtain ⟨c,hc,hc'⟩ := interRoot p k (ht _ hmax.1).2 (he x hx).2
      (ht _ hmax.1).1 hmax.2
    refine ⟨c,(ht _ hmax.1).1.trans_lt hc.1,hc.2,hc',?_⟩
    intro y hy hxy
    have hy' : y ∈ q := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy,hxy⟩
    exact (q.le_max' y hy').trans_lt hc.1
  let f : ℝ → ℝ := fun x => if hx : x ∈ s then Classical.choose (next x hx) else 0
  have spec : ∀ x ∈ s, 0 < f x ∧ f x < x ∧ eval (f x) (nextLag p k) = 0 ∧
      ∀ y ∈ s, y < x → y < f x := by
    intro x hx
    simp only [f, dif_pos hx]
    exact Classical.choose_spec (next x hx)
  have inc : StrictMonoOn f (↑s : Set ℝ) := by
    intro x hx y hy hxy
    exact (spec x hx).2.1.trans ((spec y hy).2.2.2 x hx hxy)
  have nt : t.Nonempty := ⟨0,hz⟩
  obtain ⟨z,hz',hz''⟩ := lastRoot p k (ht _ (t.max'_mem nt)).2 (ht _ (t.max'_mem nt)).1
  have znew : z ∉ s.image f := by
    intro zmem
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp zmem
    exact (not_lt.mpr (t.le_max' x (Finset.mem_insert_of_mem hx)))
      (hz'.trans (spec x hx).2.1)
  refine ⟨insert z (s.image f), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem znew, Finset.card_image_iff.mpr inc.injOn, hs]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨(ht _ (t.max'_mem nt)).1.trans_lt hz',hz''⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(spec y hy).1,(spec y hy).2.2.1⟩

theorem exactRoots {p : ℝ[X]} {n : ℕ} (h : PosRoots p n) (hn : p.natDegree ≤ n)
    (hz : p ≠ 0) :
    ∃ s : Finset ℝ, s.card = n ∧ (∀ x ∈ s, 0 < x) ∧ (∀ x, x ∈ s ↔ eval x p = 0) ∧
      p = C p.leadingCoeff * ∏ x ∈ s, (X-C x) := by
  obtain ⟨s,hs,he⟩ := h
  have sub : s.val ≤ p.roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro x hx
    exact (mem_roots hz).mpr (he x hx).2
  have eq : s.val = p.roots := by
    apply Multiset.eq_of_le_of_card_le sub
    rw [Finset.card_val,hs]
    exact (card_roots' p).trans hn
  have card : p.roots.card = p.natDegree := by
    apply le_antisymm (card_roots' p)
    rw [←eq,Finset.card_val,hs]
    exact hn
  refine ⟨s,hs,fun x hx => (he x hx).1,?_,?_⟩
  · intro x
    change x ∈ s.val ↔ eval x p = 0
    rw [eq]
    exact mem_roots hz
  have fac := (C_leadingCoeff_mul_prod_multiset_X_sub_C card).symm
  rw [←eq] at fac
  exact fac

#print axioms posNext
#print axioms exactRoots
end BrownianSpan
