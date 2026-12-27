import HighScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

def Close (x d u : R) := x-d < u ∧ u < x+d

def Near (x y : R) (P : R → R → Prop) :=
  ∃ d : R, 0 < d ∧ ∀ u v, Close x d u → Close y d v → P u v

theorem Close.grow {u : R} (h : Close x d u) (e : d ≤ r) : Close x r u := by
  unfold Close at *; grind

theorem center (hd : 0 < d) (x : R) : Close x d x := by unfold Close; grind

theorem Near.and {P Q : R → R → Prop} (u : Near x y P) (v : Near x y Q) :
    Near x y (fun a b => P a b ∧ Q a b) := by
  obtain ⟨d,p,f⟩ := u
  obtain ⟨e,q,g⟩ := v
  obtain ⟨r,h,l,t⟩ := smaller p q
  exact ⟨r,h,fun a b u v => ⟨f a b (u.grow (by grind)) (v.grow (by grind)),
    g a b (u.grow (by grind)) (v.grow (by grind))⟩⟩

theorem Near.imp {P Q : R → R → Prop} (u : Near x y P)
    (h : ∀ a b, P a b → Q a b) : Near x y Q := by
  obtain ⟨d,p,f⟩ := u
  exact ⟨d,p,fun a b u v => h a b (f _ _ u v)⟩

theorem Near.all {P : R → R → Prop} (h : ∀ a b, P a b) : Near x y P :=
  ⟨1,zero_lt_one,fun a b _ _ => h a b⟩

variable {I : Type}
/-- A directed local cover of a closed interval has a single member
    covering the interval. -/
theorem line (hc : CompleteUnit R) (ab : a < b) (U : I → R → Prop)
    (join : ∀ i j, ∃ k, ∀ t, U i t ∨ U j t → U k t)
    (loc : ∀ t, a ≤ t → t ≤ b → ∃ i d, 0 < d ∧ ∀ x, Close t d x → U i x) :
    ∃ i, ∀ x, a ≤ x → x ≤ b → U i x := by
  let S := fun u => 0 ≤ u ∧ u ≤ b-a ∧ ∃ i, ∀ x, a ≤ x → x ≤ a+u → U i x
  obtain ⟨i,d,p,l⟩ := loc a (le_refl _) (by grind)
  have h : S 0 := ⟨by grind,by grind,i,fun x hx hy => l _ (by unfold Close; grind)⟩
  obtain ⟨s,f,g⟩ := High.boundedLub hc S h (show 0 < b-a by grind)
    (fun x hx => ⟨hx.1,hx.2.1⟩)
  have u := f 0 h
  have v := g _ (fun t h => h.2.1)
  obtain ⟨j,e,q,m⟩ := loc (a+s) (by grind) (by grind)
  have aux : ∃ x, S x ∧ s-e < x := by
    apply Classical.byContradiction
    intro bad
    have := g (s-e) (fun x hx => by
      by_cases z : s-e < x
      · exact False.elim (bad ⟨x,hx,z⟩)
      grind)
    grind
  obtain ⟨t,⟨_,_,k,r⟩,l⟩ := aux
  obtain ⟨w,o⟩ := join k j
  have span : ∀ x, a ≤ x → x < a+s+e → U w x := by
    intro x hx hy
    apply o
    by_cases z : x ≤ a+t
    · exact Or.inl (r x hx z)
    exact Or.inr (m x (by unfold Close; grind))
  by_cases z : b < a+s+e
  · exact ⟨w,fun x l r => span _ l (by grind)⟩
  obtain ⟨δ,pδ,lδ,_⟩ := smaller q q
  have := f (s+δ) ⟨by grind,by grind,w,fun x l r => span _ l (by grind)⟩
  grind

theorem box (hc : CompleteUnit R) (ab : a < b) (cd : c < d) (U : I → R → R → Prop)
    (join : ∀ i j, ∃ k, ∀ x y, U i x y ∨ U j x y → U k x y)
    (loc : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → ∃ i, Near x y (U i)) :
    ∃ i, ∀ x, a ≤ x → x ≤ b → ∀ y, c ≤ y → y ≤ d → U i x y := by
  apply line hc ab (fun i x => ∀ y, c ≤ y → y ≤ d → U i x y)
  · intro i j
    obtain ⟨k,l⟩ := join i j
    refine ⟨k,?_⟩
    intro x h y l1 l2
    exact l x y (h.imp (fun e => e y l1 l2) (fun e => e y l1 l2))
  intro x l r
  let V := fun (i : I × {δ : R // 0 < δ}) y => ∀ t, Close x i.2.val t → U i.1 t y
  have p : ∀ i j, ∃ k, ∀ y, V i y ∨ V j y → V k y := by
    intro i j
    obtain ⟨k,q⟩ := join i.1 j.1
    obtain ⟨δ,h,e,g⟩ := smaller i.2.property j.2.property
    refine ⟨(k,⟨δ,h⟩),?_⟩
    intro y o t ht
    change Close x δ t at ht
    exact q _ _ (o.imp (fun f => f _ (ht.grow (by grind))) (fun f => f _ (ht.grow (by grind))))
  have w : ∀ y, c ≤ y → y ≤ d → ∃ i δ, 0 < δ ∧ ∀ t, Close y δ t → V i t := by
    intro y l1 l2
    obtain ⟨i,δ,h,q⟩ := loc x y l r l1 l2
    exact ⟨(i,⟨δ,h⟩),δ,h,fun t ht z hz => q z t hz ht⟩
  obtain ⟨i,t⟩ := line hc cd V p w
  exact ⟨i.1,i.2.val,i.2.property,fun z hz y ly hy => t y ly hy z hz⟩

#print axioms box

end DiskProof
