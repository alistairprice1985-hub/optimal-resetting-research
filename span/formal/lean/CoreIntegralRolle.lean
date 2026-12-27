import CoreIntegralCount

/-! Interlacing and elementary sign propagation for a twice differentiable
function attaining a common value at two endpoints and interior sites. -/
noncomputable section
open Set Filter Topology
namespace BrownianSpan.Obstruction

variable {a b x y : ℝ} {h f g : ℝ → ℝ}

theorem rise (d : ∀ t, HasDerivAt h (f t) t) (xy : x < y) :
    ∃ t ∈ Ioo x y, h y - h x = f t * (y-x) := by
  have c := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope h f xy c.continuousOn (fun t _ => d t)
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr xy).ne').mp e).symm⟩

theorem sameSign {D : Set ℝ} (c : Continuous f) (conn : IsPreconnected D)
    (nz : ∀ t ∈ D, f t ≠ 0) (hx : x ∈ D) (hy : y ∈ D) (pos : 0 < f x) : 0 < f y := by
  by_contra! neg
  obtain ⟨t,ht,eq⟩ := conn.intermediate_value hy hx c.continuousOn ⟨neg,pos.le⟩
  exact nz t ht eq

theorem outsideZero (d : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g)
    (tail : Tendsto f atTop (𝓝 0)) (hx : f x = 0) (hy : 0 < f y) (xy : x < y) :
    ∃ t, x < t ∧ g t = 0 := by
  obtain ⟨z,hz,ez⟩ := ((eventually_gt_atTop y).and (tail.eventually (gt_mem_nhds hy))).exists
  obtain ⟨u,hu,eu⟩ := rise d xy
  obtain ⟨v,hv,ev⟩ := rise d hz
  have up : 0 < g u :=
    pos_of_mul_pos_left (eu ▸ sub_pos.mpr (hx.trans_lt hy)) (sub_pos.mpr xy).le
  have vn : g v < 0 :=
    neg_of_mul_neg_left (ev ▸ sub_neg.mpr ez) (sub_pos.mpr hz).le
  obtain ⟨t,ht,z'⟩ := intermediate_value_Icc' (hu.2.trans hv.1).le cg.continuousOn ⟨vn.le,up.le⟩
  exact ⟨t,hu.1.trans_le ht.1,z'⟩

theorem betweenRoots {T : Finset ℝ} (d : ∀ t, HasDerivAt h (f t) t)
    (z : ∀ t ∈ T, h t = 0) :
    ∃ S : Finset ℝ, T.card ≤ S.card+1 ∧ Disjoint T S ∧
      ∀ t ∈ S, f t = 0 ∧ ∃ x ∈ T, ∃ y ∈ T, t ∈ Ioo x y := by
  have step : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ t ∈ Ioo x y,
      f t = 0 ∧ ∃ x ∈ T, ∃ y ∈ T, t ∈ Ioo x y := by
    intro x hx y hy hxy
    obtain ⟨t,ht,e⟩ := rise d hxy
    rw [z _ hy,z _ hx,sub_self] at e
    exact ⟨t,ht,(mul_eq_zero.mp e.symm).resolve_right (sub_pos.mpr hxy).ne',
      x,hx,y,hy,ht⟩
  obtain ⟨S,w,v,u,_⟩ := interlaceSet _ _ step
  exact ⟨S,w,v,u⟩

#print axioms outsideZero
end BrownianSpan.Obstruction
