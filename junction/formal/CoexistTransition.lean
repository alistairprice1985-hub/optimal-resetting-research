import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Inside (L x : R) := 0 ≤ x ∧ x ≤ L

theorem sup (hc : CompleteUnit R) {L : R} (hp : 0 < L) (S : R → Prop)
    (z : S 0) (bound : ∀ x, S x → Inside L x) :
    ∃ y, Inside L y ∧ (∀ x, S x → x ≤ y) ∧
      (∀ d, 0 < d → ∃ x, S x ∧ y-d < x) := by
  have step (x : R) : (x * L⁻¹) * L = x := by
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show L ≠ 0 by grind)]
    grind
  obtain ⟨a,u,v⟩ := hc (fun t => S (t*L)) (by simpa only [Semiring.zero_mul])
    (by
      intro x h
      obtain ⟨p,q⟩ := bound _ h
      exact ⟨(mul_le_mul_iff_of_pos_right hp).mp (by grind),
        (mul_le_mul_iff_of_pos_right hp).mp (by grind)⟩)
  have ub (x : R) (h : S x) : x ≤ a*L := by
    have e := u (x*L⁻¹) (by rw [step]; exact h)
    rw [←step x]
    exact mul_le_mul_of_nonneg_right e (le_of_lt hp)
  have lb (b : R) (h : ∀ x, S x → x ≤ b) : a*L ≤ b := by
    have e := v (b*L⁻¹) (fun x hx => (mul_le_mul_iff_of_pos_right hp).mp (by rw [step]; exact h _ hx))
    have := mul_le_mul_of_nonneg_right e (le_of_lt hp)
    rwa [step] at this
  refine ⟨a*L,⟨ub 0 z,lb L (fun x hx => (bound x hx).2)⟩,ub,?_⟩
  intro d hd
  apply Classical.byContradiction
  intro no
  have hh : ∀ x, S x → x ≤ a*L-d := by
    intro x hx
    by_cases e : a*L-d < x
    · exact False.elim (no ⟨x,hx,e⟩)
    grind
  have := lb _ hh
  grind

/-- Strict sign stability on a rectangle, the part of joint continuity used here. -/
def Stable (Y L : R) (D : R → R → R) :=
  ∀ y r, Inside Y y → Inside L r → D y r ≠ 0 →
    ∃ d, 0 < d ∧ ∀ z s, Inside Y z → Inside L s →
      y-d < z → z < y+d → r-d < s → s < r+d →
      (0 < D y r → 0 < D z s) ∧ (D y r < 0 → D z s < 0)

variable {Y L y : R} {D : R → R → R}

/-- A tube around a strictly positive fiber, from pointwise sign stability. -/
theorem tube (hc : CompleteUnit R) (lp : 0 < L) (st : Stable Y L D)
    (hy : Inside Y y) (h : ∀ r, Inside L r → 0 < D y r) :
    ∃ d, 0 < d ∧ ∀ z, Inside Y z → y-d < z → z < y+d →
      ∀ r, Inside L r → 0 < D z r := by
  let S := fun x => Inside L x ∧ ∃ d, 0 < d ∧ ∀ z, Inside Y z → y-d < z → z < y+d →
    ∀ r, 0 ≤ r → r ≤ x → 0 < D z r
  have z0 : Inside L 0 := ⟨le_refl _,le_of_lt lp⟩
  have start : S 0 := by
    have p := h 0 z0
    obtain ⟨d,dp,w⟩ := st y 0 hy z0 (by grind)
    refine ⟨z0,d,dp,?_⟩
    intro z hz a b r u v
    exact (w z r hz ⟨u,by grind⟩ a b (by grind) (by grind)).1 p
  obtain ⟨s,hs,ub,near⟩ := sup hc lp S start (fun _ t => t.1)
  have p := h s hs
  obtain ⟨d,dp,w⟩ := st y s hy hs (by grind)
  obtain ⟨x,⟨_,e,ep,f⟩,xg⟩ := near d dp
  obtain ⟨j,jp,jd,je⟩ := smaller dp ep
  have span : ∀ z, Inside Y z → y-j < z → z < y+j →
      ∀ r, Inside L r → r < s+d → 0 < D z r := by
    intro z hz a b r u v
    by_cases t : r ≤ x
    · exact f z hz (by grind) (by grind) r u.1 t
    exact (w z r hz u (by grind) (by grind) (by grind) v).1 p
  by_cases last : L < s+d
  · exact ⟨j,jp,fun z hz a b r t => span z hz a b r t (by have := t.2; grind)⟩
  have sn := hs.1
  have ext : S (s+j) := by
    refine ⟨⟨by grind,by grind⟩,j,jp,?_⟩
    intro z hz a b r u v
    exact span z hz a b r ⟨u,by grind⟩ (by grind)
  have := ub _ ext
  grind

theorem crossing (hc : CompleteUnit R) (yp : 0 < Y) (lp : 0 < L) (st : Stable Y L D)
    (h : ∀ r, Inside L r → 0 < D 0 r) (endp : D Y 0 < 0) :
    ∃ y, 0 < y ∧ y < Y ∧ (∀ r, Inside L r → 0 ≤ D y r) ∧
      ∃ r, Inside L r ∧ D y r = 0 := by
  let S := fun y => Inside Y y ∧ ∀ r, Inside L r → 0 < D y r
  have z : Inside L 0 := ⟨le_refl _,le_of_lt lp⟩
  obtain ⟨s,hs,ub,near⟩ := sup hc yp S ⟨⟨le_refl _,le_of_lt yp⟩,h⟩ (fun _ t => t.1)
  have nn : ∀ r, Inside L r → 0 ≤ D s r := by
    intro r hr
    by_cases c : D s r < 0
    · obtain ⟨d,dp,w⟩ := st s r hs hr (by grind)
      obtain ⟨x,ex,hx⟩ := near d dp
      have up := ub x ex
      have n := (w x r ex.1 hr hx (by grind) (by grind) (by grind)).2 c
      have := ex.2 r hr
      grind
    grind
  have lt : s < Y := by have := nn 0 z; have := hs.2; grind
  have fail : ∃ r, Inside L r ∧ D s r = 0 := by
    apply Classical.byContradiction
    intro no
    have strict : ∀ r, Inside L r → 0 < D s r := by
      intro r hr
      have := nn r hr
      by_cases e : D s r = 0
      · exact False.elim (no ⟨r,hr,e⟩)
      grind
    obtain ⟨d,dp,u⟩ := tube hc lp st hs strict
    obtain ⟨e,ep,ed,el⟩ := smaller dp (show 0 < Y-s by grind)
    have v : Inside Y (s+e) := by have := hs.1; exact ⟨by grind,by grind⟩
    have := ub _ ⟨v,u (s+e) v (by grind) (by grind)⟩
    grind
  obtain ⟨r,hr,e⟩ := fail
  have := h r hr
  have := hs.1
  exact ⟨s,by grind,lt,nn,r,hr,e⟩

#print axioms crossing
end Coexist
