import CoreTailPoly

/-! Isolate one point by multiplying by linear factors at the remaining
sites. This is the only step that needs the exact cardinality. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.TinyRule

variable {s : Finset ℝ} {p Q : ℝ → ℝ} {x : ℝ}

theorem isolate2 (u : Law s p) (card : s.card = 2) (hx : x ∈ s)
    (h : test s p Q 0 = 0 ∧ test s p Q 1 = 0) : Q x = 0 := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (s.erase x).card = 1 by
    rw [card_erase_of_mem hx,card])
  have ne : x ≠ y := by
    intro bad
    have m : x ∈ s.erase x := by rw [e,bad]; simp
    exact notMem_erase _ _ m
  have z : (∑ i ∈ s, p i * exp (-i*1) * (i-y) * Q i) = 0 := by
    have t : test s p Q 1 - y * test s p Q 0 = 0 := by rw [h.1,h.2,mul_zero,sub_zero]
    refine Eq.trans ?_ t
    unfold test
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [sum_eq_single_of_mem x hx] at z
  · exact (mul_eq_zero.mp z).resolve_left
      (mul_ne_zero (mul_ne_zero (u.prob x hx).ne' (exp_ne_zero _)) (sub_ne_zero.mpr ne))
  · intro i hi ix
    have a := mem_erase.mpr ⟨ix,hi⟩
    rw [e,mem_singleton] at a
    rw [a,sub_self,mul_zero,zero_mul]

theorem isolate3 (u : Law s p) (card : s.card = 3) (hx : x ∈ s)
    (h : test s p Q 0 = 0 ∧ test s p Q 1 = 0 ∧ test s p Q 2 = 0) : Q x = 0 := by
  obtain ⟨y,z,_,e⟩ := card_eq_two.mp (show (s.erase x).card = 2 by
    rw [card_erase_of_mem hx,card])
  have ne : x ≠ y ∧ x ≠ z := by
    have m : x ∉ s.erase x := notMem_erase _ _
    simpa [e] using m
  have r : (∑ i ∈ s, p i * exp (-i*1) * (i-y)*(i-z) * Q i) = 0 := by
    have t : test s p Q 2 - (y+z) * test s p Q 1 + y*z * test s p Q 0 = 0 := by
      rw [h.1,h.2.1,h.2.2]; ring
    refine Eq.trans ?_ t
    unfold test
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [sum_eq_single_of_mem x hx] at r
  · exact (mul_eq_zero.mp r).resolve_left (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (u.prob x hx).ne' (exp_ne_zero _)) (sub_ne_zero.mpr ne.1))
      (sub_ne_zero.mpr ne.2))
  · intro i hi ix
    have a := mem_erase.mpr ⟨ix,hi⟩
    rw [e,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl <;> simp

end ResetSpanCheck.TinyRule
