import CoreIntegralTurns

/-! The sign on the interior is fixed by the second derivative test at
every interior zero, connectedness, and the derivative at the last site. -/
noncomputable section
open Set Filter Topology
namespace BrownianSpan.Obstruction

variable {h f g : ℝ → ℝ} {S : Finset ℝ} {a B z : ℝ}

theorem localPositive (d : ∀ x, HasDerivAt h (f x) x)
    (d' : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g)
    (u : h z = 0) (v : f z = 0) (p : 0 < g z) :
    ∀ᶠ y in 𝓝 z, 0 ≤ h y := by
  have openG : {t | 0 < g t} ∈ 𝓝 z := cg.continuousAt (Ioi_mem_nhds p)
  obtain ⟨l,r,ll,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp openG
  filter_upwards [Ioo_mem_nhds ll.1 ll.2] with y hy
  rcases lt_trichotomy y z with lt|eq|gt
  · obtain ⟨t,ht,et⟩ := rise d lt
    obtain ⟨x,hx,ex⟩ := rise d' ht.2
    have px : 0 < g x := sub ⟨hy.1.trans (ht.1.trans hx.1),hx.2.trans ll.2⟩
    have neg : f t < 0 := by linarith only [ex,v,mul_pos px (sub_pos.mpr ht.2)]
    linarith only [et,u,mul_neg_of_neg_of_pos neg (sub_pos.mpr lt)]
  · exact eq ▸ u.ge
  · obtain ⟨t,ht,et⟩ := rise d gt
    obtain ⟨x,hx,ex⟩ := rise d' ht.1
    have px : 0 < g x := sub ⟨ll.1.trans hx.1,hx.2.trans (ht.2.trans hy.2)⟩
    have pos : 0 < f t := by linarith only [ex,v,mul_pos px (sub_pos.mpr ht.1)]
    linarith only [et,u,mul_pos pos (sub_pos.mpr gt)]

namespace Fit
variable (e : Fit h f g S a B)
include e

theorem cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (e.d' x).continuousAt
theorem ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (e.d x).continuousAt

theorem signNear (hz : z ∈ Ioo a B) :
    (∀ᶠ y in 𝓝 z, 0 ≤ h y) ∨ (∀ᶠ y in 𝓝 z, h y ≤ 0) := by
  rcases lt_trichotomy (h z) 0 with neg|eq|pos
  · exact .inr (e.ch.continuousAt.eventually (gt_mem_nhds neg) |>.mono fun _ ht => ht.le)
  · obtain ⟨_,_,_,finite⟩ := e.firstRoots
    have v := e.inner z (finite z eq) hz.1 hz.2
    rcases lt_or_gt_of_ne (e.secondRoots.1 z v) with gneg|gpos
    · right
      have ev := localPositive (h:=fun x => -h x) (f:=fun x => -f x)
        (g:=fun x => -g x) (fun t => (e.d t).neg) (fun t => (e.d' t).neg)
        e.cg.neg (by simp [eq]) (by simp [v]) (neg_pos.mpr gneg)
      exact ev.mono fun _ hy => neg_nonneg.mp hy
    · exact .inl (localPositive e.d e.d' e.cg eq v gpos)
  · exact .inl (e.ch.continuousAt.eventually (lt_mem_nhds pos) |>.mono fun _ ht => ht.le)

theorem witness : ∃ x ∈ Ioo a B, h x < 0 := by
  have openF : {t | 0 < f t} ∩ Ioi a ∈ 𝓝 B :=
    inter_mem (e.cf.continuousAt (Ioi_mem_nhds (e.positiveAfter _ le_rfl)))
      (Ioi_mem_nhds e.ab)
  obtain ⟨l,r,ll,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp openF
  obtain ⟨x,lx,xb⟩ := exists_between ll.1
  obtain ⟨t,ht,qt⟩ := rise e.d xb
  have pt : 0 < f t := (sub ⟨lx.trans ht.1,ht.2.trans ll.2⟩).1
  refine ⟨x,⟨(sub ⟨lx,xb.trans ll.2⟩).2,xb⟩,?_⟩
  linarith only [qt,e.zero _ e.right,mul_pos pt (sub_pos.mpr xb)]

theorem interiorSign {z : ℝ} (hz : z ∈ Ioo a B) : h z ≤ 0 := by
  by_contra! pos
  let U := interior {t | 0 ≤ h t}
  let V := interior {t | h t ≤ 0}
  have cov : Ioo a B ⊆ U ∪ V := by
    intro y hy
    rcases e.signNear hy with l|r
    · exact .inl (mem_interior_iff_mem_nhds.mpr l)
    · exact .inr (mem_interior_iff_mem_nhds.mpr r)
  have up : (Ioo a B ∩ U).Nonempty :=
    ⟨z,hz,mem_interior_iff_mem_nhds.mpr
      ((e.signNear hz).resolve_right (fun ev => pos.not_ge ev.self_of_nhds))⟩
  obtain ⟨x,hx,neg⟩ := e.witness
  have down : (Ioo a B ∩ V).Nonempty :=
    ⟨x,hx,mem_interior_iff_mem_nhds.mpr
      ((e.signNear hx).resolve_left (fun ev => neg.not_ge ev.self_of_nhds))⟩
  obtain ⟨w,_,hw⟩ := isPreconnected_Ioo U V isOpen_interior isOpen_interior cov up down
  have nn : U ∩ V ∈ 𝓝 w := (isOpen_interior.inter isOpen_interior).mem_nhds hw
  obtain ⟨l,r,hwr,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nn
  obtain ⟨y,hy,ny⟩ := (Ioo_infinite (hwr.1.trans hwr.2)).exists_notMem_finset S
  have p : y ∈ {t | 0 ≤ h t} := interior_subset (sub hy).1
  have q : y ∈ {t | h t ≤ 0} := interior_subset (sub hy).2
  obtain ⟨_,_,_,finite⟩ := e.firstRoots
  exact ny (finite y (le_antisymm q p))

#print axioms interiorSign
end Fit
end BrownianSpan.Obstruction
