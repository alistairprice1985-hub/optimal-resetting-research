import CoreIntegralInterior

/-! The signs required for the integral obstruction follow from the
endpoint interpolation equations and derivative root bounds. -/
noncomputable section
open Set Filter Topology
namespace BrownianSpan.Obstruction.Fit
variable {h f g : ℝ → ℝ} {S : Finset ℝ} {a B : ℝ} (e : Fit h f g S a B)
include e

theorem leftNegative : f a < 0 := by
  obtain ⟨T,sz,w,_⟩ := e.firstRoots
  have ne : f a ≠ 0 := fun z =>
    (w _ (e.capF.all sz (fun _ hu => (w _ hu).1) z)).2.1.false
  refine lt_of_le_of_ne ?_ ne
  by_contra! pos
  have openF : {t | 0 < f t} ∩ Iio B ∈ 𝓝 a :=
    inter_mem (e.cf.continuousAt (Ioi_mem_nhds pos)) (Iio_mem_nhds e.ab)
  obtain ⟨l,r,ll,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp openF
  obtain ⟨x,ax,xr⟩ := exists_between ll.2
  obtain ⟨t,ht,qt⟩ := rise e.d ax
  have pt : 0 < f t := (sub ⟨ll.1.trans ht.1,ht.2.trans xr⟩).1
  have sign := e.interiorSign (z:=x) ⟨ax,(sub ⟨ll.1.trans ax,xr⟩).2⟩
  linarith only [qt,e.zero _ e.left,sign,mul_pos pt (sub_pos.mpr ax)]

theorem convex : ConvexOn ℝ (Icc 0 a) h := by
  obtain ⟨r,ar,zero,nz⟩ := e.secondRoots.2
  obtain ⟨t,ht,eq⟩ := rise e.d' ar
  have gt : 0 < g t :=
    pos_of_mul_pos_left (eq ▸ sub_pos.mpr (e.leftNegative.trans_eq zero.symm)) (sub_pos.mpr ar).le
  have df : deriv h = f := funext fun x => (e.d x).deriv
  have dg : deriv f = g := funext fun x => (e.d' x).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) e.ch.continuousOn
  · exact fun t _ => (e.d t).differentiableAt.differentiableWithinAt
  · rw [df]
    exact fun t _ => (e.d' t).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv h) x
    rw [df,dg]
    have xa : x ≤ a := (interior_subset hx).2
    exact (sameSign e.cg (isPreconnected_Iic (a:=r)) nz ht.2.le (xa.trans ar.le) gt).le

theorem afterLeft {x : ℝ} (ax : a ≤ x) : h x ≤ 1 := by
  rcases ax.eq_or_lt with rfl|ax
  · rw [e.zero _ e.left]
    exact zero_le_one
  rcases lt_or_ge x B with xb|xb
  · exact (e.interiorSign ⟨ax,xb⟩).trans zero_le_one
  by_contra! large
  obtain ⟨y,xy,hy⟩ := ((eventually_gt_atTop x).and
    (e.endH.eventually (gt_mem_nhds large))).exists
  obtain ⟨t,ht,et⟩ := rise e.d xy
  have pos := mul_pos (e.positiveAfter t (xb.trans ht.1.le)) (sub_pos.mpr xy)
  exact (sub_neg.mpr hy).not_ge (et ▸ pos.le)

#print axioms convex
#print axioms afterLeft
end BrownianSpan.Obstruction.Fit
