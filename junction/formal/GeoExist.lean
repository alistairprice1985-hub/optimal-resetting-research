import GeoSub
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Geo
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K L m a b x y u v H : R} {g : R → R}

theorem existence (hc : CompleteUnit R) (h : Mass g L K m) :
    ∃ F, Integral g L (F L) F := by
  classical
  let F := fun t => if e : 0 ≤ t ∧ t ≤ L then
    Classical.choose (supSub hc h e.1 e.2) else (0:R)
  have bounds (t : R) (l : 0 ≤ t) (u : t ≤ L) :
      (∀ x, Values g L t x → x ≤ F t) ∧
      ∀ y, (∀ x, Values g L t x → x ≤ y) → F t ≤ y := by
    dsimp only [F]
    rw [dif_pos (show 0 ≤ t ∧ t ≤ L from ⟨l,u⟩)]
    exact Classical.choose_spec (supSub hc h l u)
  have e0 : F 0 = 0 := by
    have q := bounds 0 (le_refl 0) (le_of_lt h.len)
    have p := q.1 0 ⟨_,zeroSub,rfl⟩
    have w := q.2 0 (by
      rintro x ⟨f,s,e⟩
      have := s.zero
      grind)
    grind
  refine ⟨F,e0,rfl,?_⟩
  intro a b l ab u
  have sa := bounds a l (le_trans ab u)
  have sb := bounds b (le_trans l ab) u
  have q := sa.2 (F b-(b-a)*(g a)^2) (by
    rintro x ⟨f,s,e⟩
    have p := sb.1 _ ⟨_,extendSub h s l (le_trans ab u),extendRight ab⟩
    grind)
  have t := sb.2 (F a+(b-a)*(g b)^2) (by
    rintro x ⟨f,s,e⟩
    have p := sa.1 (f a) ⟨f,s,rfl⟩
    have z := (s.inc a b l ab u).2
    grind)
  grind

variable {F G : R → R} {J : R}
theorem dom (hc : CompleteUnit R) (h : Mass g L K m) (i : Integral g L H F)
    (j : Integral g L J G) : H ≤ J := by
  have k := h.pos
  have q := compare (g:=fun t => 3*K*(G t-F t)) hc h.len h.cost (by
    intro a b ha ab bl
    have p := h.gap ha ab bl
    have u := mul_le_mul_of_nonneg_left (i.cells a b ha ab bl).2 (show 0 ≤ 3*K by grind)
    have v := mul_le_mul_of_nonneg_left (j.cells a b ha ab bl).1 (show 0 ≤ 3*K by grind)
    grind)
  dsimp only at q
  rw [i.zero,j.zero,i.last,j.last] at q
  exact YLow.cancel k (by grind)

theorem uniqueIntegral (hc : CompleteUnit R) (h : Mass g L K m) (i : Integral g L H F)
    (j : Integral g L J G) : H=J := by
  have := dom hc h i j
  have := dom hc h j i
  grind

#print axioms existence
#print axioms uniqueIntegral
end Short.Geo
