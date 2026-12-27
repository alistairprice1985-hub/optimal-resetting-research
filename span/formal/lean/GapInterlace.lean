import GapSigns

/-! An explicit finite set of interlacing Rolle points, disjoint from all
of the selected zeros. This is used when tracking sums of multiplicities. -/
noncomputable section
open Real Polynomial Set
namespace BrownianSpan

theorem interlaceSet (S : Finset ℝ) (P : ℝ → Prop)
    (cross : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ z ∈ Ioo x y, P z) :
    ∃ T : Finset ℝ, S.card ≤ T.card + 1 ∧ Disjoint S T ∧
      (∀ t ∈ T, P t) ∧ (∀ t ∈ T, ∃ y ∈ S, t < y) := by
  classical
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨∅,by simp⟩
  | step y S top ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp⟩
    obtain ⟨T,size,d,pt,bnd⟩ := ih (fun x hx u hu => cross x
      (Finset.mem_insert_of_mem hx) u (Finset.mem_insert_of_mem hu))
    let x := S.max' ne
    have hx : x ∈ S := S.max'_mem ne
    obtain ⟨z,hz,pz⟩ := cross x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_self _ _) (top x hx)
    have left (t : ℝ) (ht : t ∈ T) : t < z := by
      obtain ⟨u,hu,h⟩ := bnd t ht
      exact h.trans ((S.le_max' u hu).trans_lt hz.1)
    have yn : y ∉ S := fun h => (top y h).false
    have zn : z ∉ T := fun h => (left z h).false
    refine ⟨insert z T,?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem yn,Finset.card_insert_of_notMem zn]
      omega
    · apply Finset.disjoint_left.mpr
      intro t hs ht
      rcases Finset.mem_insert.mp hs with rfl|hs <;>
        rcases Finset.mem_insert.mp ht with h|ht
      · exact hz.2.ne h.symm
      · exact hz.2.not_ge (left _ ht).le
      · subst t
        exact hz.1.not_ge (S.le_max' z hs)
      · exact Finset.disjoint_left.mp d hs ht
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact pz
      · exact pt t ht
    · intro t ht
      refine ⟨y,Finset.mem_insert_self _ _,?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hz.2
      · exact (left t ht).trans hz.2

namespace Layout
variable {n : ℕ} (a : Layout n) (ν r : ℝ)

theorem rolleSet {S : Finset ℝ} {P : ℝ[X]}
    (zero : ∀ x ∈ S, a.defect ν x P = 0) :
    ∃ T : Finset ℝ, S.card ≤ T.card + 1 ∧ Disjoint S T ∧
      ∀ t ∈ T, a.defect ν t ((C r-X)*P) = 0 := by
  have cross : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ z ∈ Ioo x y,
      a.defect ν z ((C r-X)*P) = 0 := by
    intro x hx y hy xy
    obtain ⟨z,hz,eq⟩ := a.shiftedRise ν r P xy
    rw [zero x hx,zero y hy,mul_zero,mul_zero,sub_zero] at eq
    have h := (mul_eq_zero.mp eq.symm).resolve_right (sub_pos.mpr xy).ne'
    exact ⟨z,hz,(mul_eq_zero.mp h).resolve_left (exp_pos _).ne'⟩
  obtain ⟨T,size,d,h,_⟩ := interlaceSet S _ cross
  exact ⟨T,size,d,h⟩

#print axioms rolleSet
end Layout
end BrownianSpan

