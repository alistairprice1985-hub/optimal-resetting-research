import CoreIntegralRolle

/-! Exhaust the available derivative roots in the endpoint interpolation problem. -/
noncomputable section
open Set Filter Topology
namespace BrownianSpan.Obstruction

structure Fit (h f g : ℝ → ℝ) (S : Finset ℝ) (a B : ℝ) : Prop where
  ab : a < B
  left : a ∈ S
  right : B ∈ S
  range : ∀ t ∈ S, t ∈ Icc a B
  zero : ∀ t ∈ S, h t = 0
  inner : ∀ t ∈ S, a < t → t < B → f t = 0
  d : ∀ x, HasDerivAt h (f x) x
  d' : ∀ x, HasDerivAt f (g x) x
  cg : Continuous g
  endH : Tendsto h atTop (𝓝 1)
  endF : Tendsto f atTop (𝓝 0)
  capF : AtMost (2*S.card-3) f
  capG : AtMost (2*S.card-3) g

namespace Fit
variable {h f g : ℝ → ℝ} {S : Finset ℝ} {a B : ℝ} (e : Fit h f g S a B)
include e

theorem size : 2 ≤ S.card := by
  exact Finset.one_lt_card.mpr ⟨a,e.left,B,e.right,e.ab.ne⟩

theorem firstRoots :
    ∃ T : Finset ℝ, 2*S.card-3 ≤ T.card ∧
      (∀ t ∈ T, f t = 0 ∧ t ∈ Ioo a B) ∧
      (∀ t, h t = 0 → t ∈ S) := by
  let I := (S.erase a).erase B
  have sub : I ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have qi : I.card = S.card-2 := by
    have hb := Finset.mem_erase.mpr ⟨e.ab.ne',e.right⟩
    unfold I
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem e.left]
    omega
  have wi (t : ℝ) (ht : t ∈ I) : f t = 0 ∧ t ∈ Ioo a B := by
    obtain ⟨nb,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨na,ht⟩ := Finset.mem_erase.mp ht
    have la := (e.range t ht).1.lt_of_ne na.symm
    have ub := (e.range t ht).2.lt_of_ne nb
    exact ⟨e.inner t ht la ub,la,ub⟩
  have two := e.size
  obtain ⟨U,sz,dis,roots⟩ := betweenRoots e.d e.zero
  refine ⟨I ∪ U,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_left sub dis)]
    omega
  · intro t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact wi t ht
    · obtain ⟨w,x,hx,y,hy,l,u⟩ := roots t ht
      exact ⟨w,(e.range _ hx).1.trans_lt l,u.trans_le (e.range _ hy).2⟩
  · intro t ht
    by_contra no
    have z : ∀ x ∈ insert t S, h x = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ht
      · exact e.zero _ hx
    obtain ⟨V,ss,dv,rv⟩ := betweenRoots e.d z
    have bound := e.capF (I ∪ V) (by
      intro y hy
      rcases Finset.mem_union.mp hy with w|w
      · exact (wi _ w).1
      · exact (rv _ w).1)
    rw [Finset.card_insert_of_notMem no] at ss
    have sub' : I ⊆ insert t S := sub.trans (Finset.subset_insert _ _)
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left sub' dv)] at bound
    omega

theorem positiveAfter : ∀ x, B ≤ x → 0 < f x := by
  obtain ⟨T,sz,w,_⟩ := e.firstRoots
  obtain ⟨t,ht,hp⟩ := ((eventually_gt_atTop B).and
    (e.endH.eventually (lt_mem_nhds zero_lt_one))).exists
  obtain ⟨y,hy,eq⟩ := rise e.d ht
  have fy : 0 < f y := pos_of_mul_pos_left
    (eq ▸ sub_pos.mpr ((e.zero B e.right).trans_lt hp)) (sub_pos.mpr ht).le
  intro x hx
  have cf := continuous_iff_continuousAt.mpr fun z => (e.d' z).continuousAt
  refine sameSign cf isPreconnected_Ici ?_ hy.1.le hx fy
  intro z hz he
  have mem := e.capF.all sz (fun u hu => (w _ hu).1) he
  exact (w _ mem).2.2.not_ge hz

#print axioms positiveAfter
end Fit
end BrownianSpan.Obstruction
