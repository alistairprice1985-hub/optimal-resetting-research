import ShortSlope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

variable {f g w : R → R} {a b : R}

def Well (f : R → R) (x : R) : Prop :=
  0 ≤ x ∧ ∃ δ, 0 < δ ∧ ∀ y, 0 ≤ y → x-δ < y → y < x+δ → f x ≤ f y

theorem D.well (d : D f g) {x : R} (l : Well f x) :
    0 ≤ g x ∧ (0 < x → g x=0) := by
  obtain ⟨p,e,h,mn⟩ := l
  obtain ⟨s,hs,v,hv,E⟩ := d.jet x p
  obtain ⟨u,hu,i,j⟩ := smaller h hs
  constructor
  · apply Classical.byContradiction
    intro hn
    obtain ⟨t,ht,sign⟩ := keepsign (show 0 < -g x by grind) (t:=(0:R))
      (by grind) zero_le_one hv.neg
    obtain ⟨z,hz,k,w⟩ := smaller hu ht
    have h1 := mn (x+z) (by grind) (by grind) (by grind)
    rw [E z (by grind) (by grind) (by grind)] at h1
    have h2 := mul_pos hz (sign z (by grind) w)
    grind
  · intro pos
    obtain ⟨z,hz,i1,j1⟩ := smaller hu pos
    apply fermat (t:=(0:R)) (by grind) zero_le_one hz hv
    intro y l r
    have h1 := mn (x+y) (by grind) (by grind) (by grind)
    rw [E y (by grind) (by grind) (by grind)] at h1
    grind

theorem D.attain (d : D f g) (hc : CompleteUnit R)
    (growth : ∀ r, 0 ≤ r → r ≤ 24*f r) :
    ∃ x, 0 ≤ x ∧ ∀ r, 0 ≤ r → f x ≤ f r := by
  have z := growth 0 (by grind)
  obtain ⟨x,i,j,mn⟩ := d.minimum hc (a:=0) (by grind) (show (0:R)<24*f 0+1 by grind)
  refine ⟨x,i,?_⟩
  intro r p
  by_cases u : r ≤ 24*f 0+1
  · exact mn r p u
  have k := mn 0 (by grind) (by grind)
  have t := growth r p
  grind

theorem noTwo (d : D f g) (wa : Well f a) (wb : Well f b) (h : a < b)
    (nw : ∀ t, 0 ≤ t → 0 ≤ w t)
    (up : ∀ x y, 0 ≤ x → x < y → w x*g x < w y*g y) : False := by
  have p := mul_nonneg (nw a wa.1) (d.well wa).1
  have q := (d.well wb).2 (lt_of_le_of_lt wa.1 h)
  have t := up a b wa.1 h
  rw [q] at t
  grind

/-- Existence of a single global minimizer that is the unique local minimum. -/
def UniqueWell (f : R → R) :=
  ∃ x, 0 ≤ x ∧ (∀ r, 0 ≤ r → f x ≤ f r) ∧ ∀ y, Well f y ↔ y=x

theorem unique (d : D f g) (hc : CompleteUnit R) (growth : ∀ r, 0 ≤ r → r ≤ 24*f r)
    (nw : ∀ t, 0 ≤ t → 0 ≤ w t)
    (up : ∀ x y, 0 ≤ x → x < y → w x*g x < w y*g y) : UniqueWell f := by
  obtain ⟨x,i,mn⟩ := d.attain hc growth
  have wx : Well f x := ⟨i,1,zero_lt_one,fun r l _ _ => mn r l⟩
  refine ⟨x,i,mn,?_⟩
  intro y
  constructor
  · intro wy
    rcases LinearOrder.trichotomy y x with h | h | h
    · exact (noTwo d wy wx h nw up).elim
    · exact h
    · exact (noTwo d wx wy h nw up).elim
  · intro e
    rw [e]
    exact wx

theorem oneZero (up : ∀ x y, 0 ≤ x → x < y → w x*g x < w y*g y)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (ga : g a=0) (gb : g b=0) : a=b := by
  rcases LinearOrder.trichotomy a b with h | h | h
  · have t := up a b pa h
    rw [ga,gb] at t
    grind
  · exact h
  · have t := up b a pb h
    rw [ga,gb] at t
    grind

#print axioms unique
#print axioms oneZero
end Short
