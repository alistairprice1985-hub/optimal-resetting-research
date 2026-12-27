import GeoArea
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Geo
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K L m a b x y u v H : R} {g : R → R}

structure SubArea (g : R → R) (L : R) (f : R → R) : Prop where
  zero : f 0 = 0
  inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → f a ≤ f b ∧ f b-f a ≤ (b-a)*(g b)^2

variable {f : R → R}

theorem zeroSub : SubArea g L (fun _ => 0) := by
  refine ⟨rfl,?_⟩
  intro a b _ ab _
  have := mul_nonneg (show 0 ≤ b-a by grind) (sq_nonneg (a:=g b))
  grind

theorem Mass.sq (h : Mass g L K m) (ha : 0 ≤ a) (ab : a ≤ b) (bl : b ≤ L) :
    (g a)^2 ≤ (g b)^2 := by
  have p := (h.range ha (le_trans ab bl)).1
  have l := (h.inc a b ha ab bl).1
  have := YLow.product p p l l
  grind

noncomputable def extend (g f : R → R) (x t : R) : R :=
  open Classical in
  if t ≤ x then f t else f x+(t-x)*(g x)^2

theorem extendLeft (ha : a ≤ x) : extend g f x a = f a := by
  unfold extend
  split <;> grind

theorem extendRight (ha : x ≤ a) : extend g f x a = f x+(a-x)*(g x)^2 := by
  unfold extend
  split
  · have e : a=x := by grind
    rw [e]; grind
  · rfl

theorem extendSub (h : Mass g L K m) (s : SubArea g L f) (lo : 0 ≤ x) (hi : x ≤ L) :
    SubArea g L (extend g f x) := by
  refine ⟨(extendLeft lo).trans s.zero,?_⟩
  intro a b ha ab bl
  by_cases e : b ≤ x
  · rw [extendLeft e,extendLeft (le_trans ab e)]
    exact s.inc a b ha ab bl
  have p : x ≤ b := by grind
  have u := sq_nonneg (a:=g x)
  have v := h.sq lo p bl
  rw [extendRight p]
  by_cases l : a ≤ x
  · rw [extendLeft l]
    have w := s.inc a x ha l hi
    have := mul_nonneg (show 0 ≤ b-x by grind) u
    have := mul_le_mul_of_nonneg_left v (show 0 ≤ b-a by grind)
    grind
  rw [extendRight (show x ≤ a by grind)]
  have := mul_nonneg (show 0 ≤ b-a by grind) u
  have := mul_le_mul_of_nonneg_left v (show 0 ≤ b-a by grind)
  grind

def Values (g : R → R) (L a u : R) : Prop := ∃ f, SubArea g L f ∧ f a=u

theorem supSub (hc : CompleteUnit R) (h : Mass g L K m) (ha : 0 ≤ a) (al : a ≤ L) :
    ∃ t, (∀ x, Values g L a x → x ≤ t) ∧ ∀ y, (∀ x, Values g L a x → x ≤ y) → t ≤ y := by
  have hm := h.total
  have pos := mul_pos h.len (mul_pos hm hm)
  apply High.boundedLub hc _ ⟨_,zeroSub,rfl⟩ pos
  rintro u ⟨f,s,e⟩
  have nn := s.zero
  have v := s.inc 0 a (by grind) ha al
  have sq := h.sq ha al (le_refl _)
  rw [h.last] at sq
  have := YLow.product ha (sq_nonneg (a:=g a)) al sq
  grind

#print axioms supSub
end Short.Geo
