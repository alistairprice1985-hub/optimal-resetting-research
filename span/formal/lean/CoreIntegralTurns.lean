import CoreIntegralFit

/-! Second derivative roots, including the required extra root past the last turn. -/
noncomputable section
open Set Filter Topology
namespace BrownianSpan.Obstruction.Fit
variable {h f g : ℝ → ℝ} {S : Finset ℝ} {a B : ℝ} (e : Fit h f g S a B)
include e

theorem secondRoots :
    (∀ x, f x = 0 → g x ≠ 0) ∧
    ∃ r, a < r ∧ f r = 0 ∧ ∀ x, x ≤ r → g x ≠ 0 := by
  obtain ⟨T,sz,w,_⟩ := e.firstRoots
  have two := e.size
  have ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have l := T.min'_mem ne
  have u := T.max'_mem ne
  obtain ⟨y,hy,yz⟩ := outsideZero e.d' e.cg e.endF
    (w _ u).1 (e.positiveAfter B le_rfl) (w _ u).2.2
  obtain ⟨U,num,dis,roots⟩ := betweenRoots (T:=T) e.d' (fun x hx => (w x hx).1)
  have late (x : ℝ) (hx : x ∈ T) : x < y := (T.le_max' x hx).trans_lt hy
  have miss : y ∉ U := by
    intro m
    obtain ⟨_,_,_,v,hv,_,yv⟩ := roots _ m
    exact (late v hv).not_ge yv.le
  have enough : 2*S.card-3 ≤ (insert y U).card := by
    rw [Finset.card_insert_of_notMem miss]
    omega
  have all (x) (z : g x = 0) : x ∈ insert y U := e.capG.all enough (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact yz
    · exact (roots _ ht).1) z
  constructor
  · intro x hx gx
    have xT := e.capF.all sz (fun t ht => (w t ht).1) hx
    rcases Finset.mem_insert.mp (all _ gx) with rfl|m
    · exact (late _ xT).false
    · exact Finset.disjoint_left.mp dis xT m
  · refine ⟨_,(w _ l).2.1,(w _ l).1,?_⟩
    intro x xl gx
    rcases Finset.mem_insert.mp (all _ gx) with rfl|m
    · exact (late _ l).not_ge xl
    · obtain ⟨_,u,hu,_,_,hit,_⟩ := roots _ m
      exact hit.not_ge (xl.trans (T.min'_le u hu))

#print axioms secondRoots
end BrownianSpan.Obstruction.Fit
