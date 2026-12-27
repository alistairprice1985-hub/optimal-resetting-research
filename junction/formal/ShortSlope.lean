import ShortCalculus
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

variable {f g u v : R → R} {a b : R}

/-- A negative minimum away from zero cannot have positive derivative,
even if it is at the right endpoint of the comparison interval. -/
theorem D.noDip (d : D f g) (hc : CompleteUnit R) (start : 0 ≤ f 0)
    (up : ∀ t, 0 ≤ t → f t < 0 → 0 < g t) (hb : 0 ≤ b) : 0 ≤ f b := by
  by_cases h : b = 0
  · rw [h]; exact start
  obtain ⟨x,l,u,mn⟩ := d.minimum hc (a:=0) (by grind) (show (0:R)<b by grind)
  apply Classical.byContradiction
  intro hn
  have v := mn b hb (le_refl _)
  have n : f x < 0 := by grind
  have p : 0 < x := by grind
  obtain ⟨s,hs,w,hw,exp⟩ := d.jet x l
  obtain ⟨t,ht,sign⟩ := keepsign (up x l n) (t:=(0:R)) (by grind) zero_le_one hw
  obtain ⟨a,ha,i,j⟩ := smaller hs ht
  obtain ⟨y,hy,k,e⟩ := smaller ha p
  have h1 := mn (x+(-y)) (by grind) (by grind)
  rw [exp (-y) (by grind) (by grind) (by grind)] at h1
  have := mul_neg_of_neg_of_pos (show -y < 0 by grind) (sign (-y) (by grind) (by grind))
  grind

theorem D.strict (d : D f g) (hc : CompleteUnit R) (l : 0 ≤ a) (h : a < b)
    (up : ∀ t, a < t → t < b → 0 < g t) : f a < f b := by
  have s := ((D.const (b-a)).mul (d.sub (D.const (f a)))).sub
    ((D.const (f b-f a)).mul (D.id.sub (D.const a)))
  obtain ⟨x,i,j,q⟩ := s.rolle hc l h (by grind)
  try dsimp only at q
  have := mul_pos (show 0 < b-a by grind) (up x i j)
  grind

theorem D.rising (d : D f g) (hc : CompleteUnit R) (start : 0 ≤ f 0)
    (nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hb : 0 ≤ b) : 0 ≤ f b := by
  by_cases h : b=0
  · rw [h]; exact start
  obtain ⟨F,G,d,k⟩ := (D.const 0).sub d
  have v := d.decreases hc (show (0:R)<0+1 by grind) (show 0+1≤b+1 by grind) (by
    intro x l u
    have p := (k (x-1) (by grind)).2
    rw [show x-1+1=x by grind] at p
    have := nn (x-1) (by grind)
    try dsimp only at p
    grind)
  rw [(k 0 (by grind)).1,(k b hb).1] at v
  try dsimp only at v
  grind

/-- First- and second-derivative data are for ordinary derivatives. -/
structure Curve (x : R → Jet R) : Prop where
  diff : D (fun r => (x r).v) (fun r => (x r).d)
  twice : D (fun r => (x r).d) (fun r => (x r).dd)

variable {A X : R → Jet R}

theorem shapeAll (hc : CompleteUnit R) (d : Curve A)
    (start : (A 0).v ≤ 12*(A 0).d)
    (data : ∀ r, 0 ≤ r → 0 ≤ (A r).v ∧ 0 ≤ (A r).d ∧ 0 ≤ (A r).dd)
    (hr : 0 ≤ r) : Shape r (A r) := by
  have der := (((D.const 12).add D.id).mul d.twice).sub d.diff
  obtain ⟨i,j,k⟩ := data r hr
  have low := der.rising hc (by grind) (by
    intro t ht
    have := mul_nonneg (show 0 ≤ 12+t by grind) (data t ht).2.2
    try dsimp only
    grind) hr
  try dsimp only at low
  exact ⟨i,j,k,by grind⟩

theorem shortAll (hc : CompleteUnit R) (d : Curve X)
    (start : 0 ≤ (X 0).v+12*(X 0).d)
    (data : ∀ r, 0 ≤ r → Tail (X r)) (hr : 0 ≤ r) : Small r (X r) := by
  have der := d.diff.add (((D.const 12).add D.id).mul d.twice)
  refine ⟨data r hr,der.noDip hc (by grind) ?_ hr⟩
  intro z l h
  try dsimp only at h ⊢
  have t := data z l
  have v := t.nn
  have u : (X z).d < 0 := by
    by_cases p : 0 ≤ (X z).d
    · have := mul_nonneg (show 0 ≤ 12+z by grind) p
      grind
    grind
  have p := mul_pos_of_neg_of_neg u h
  have b := mul_le_mul_of_nonneg_left t.moment (show 0 ≤ 12+z by grind)
  have key : 0 < (X z).v*(2*(X z).d+(12+z)*(X z).dd) := by grind
  by_cases bad : 2*(X z).d+(12+z)*(X z).dd ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos v bad
    grind
  grind

#print axioms shapeAll
#print axioms shortAll
end Short
