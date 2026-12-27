import AsymWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Cr Band
variable {m a b Y : R}
theorem left (c : Witness w H z) : Mix z.m z.a (mass z) := by
  have h := c.a
  have t := c.K
  exact ⟨h,mul_pos (by grind) (show 0 < 3*z.a by grind),c.mdef.symm⟩
theorem right (c : Witness w H z) : Mix z.n 1 z.d := ⟨zero_lt_one,c.dpos,c.n.symm⟩

theorem firstPlan (hc : CompleteUnit R) (c : Witness w H z) :
    Plan ((left c).mix (unitLaw hc)) (near z) z.Y := by
  have ha := le_of_lt c.a
  constructor
  · intro y
    apply Mix.space
    · rintro ⟨i,t⟩
      have := mul_nonneg ha t.property.1
      have := mul_le_mul_of_nonneg_left t.property.2 ha
      have := c.length
      have := c.L
      cases i <;> simp only [near,Inside] <;> grind
    intro i x y h
    have := mul_le_mul_of_nonneg_left h ha
    cases i <;> simp only [near] <;> grind
  intro y u d _ _ l h t
  unfold near
  grind

theorem otherPlan (hc : CompleteUnit R) (c : Witness w H z) :
    Plan ((right c).mix (unitLaw hc)) (far z) z.Y := by
  have ha := le_of_lt c.t
  constructor
  · intro y
    apply Mix.space
    · rintro ⟨i,t⟩
      have := mul_nonneg ha t.property.1
      have := mul_le_mul_of_nonneg_left t.property.2 ha
      have := c.fits
      have q : Inside z.Y (put z.Y y) := by
        unfold put; split
        · assumption
        exact ⟨le_refl _,le_of_lt c.ypos⟩
      cases i
      · exact t.property
      obtain ⟨_,_⟩ := q
      change Inside 1 (put z.Y y+z.t*t.val)
      unfold Inside
      grind
    intro i x y h
    have := mul_le_mul_of_nonneg_left h ha
    cases i <;> simp only [far] <;> grind
  intro y u d i j l h t
  simp only [far,put,if_pos i,if_pos j]
  split <;> grind

noncomputable def primary (hc : CompleteUnit R) (c : Witness w H z) :=
  (firstPlan hc c).data hc c.m
noncomputable def other (hc : CompleteUnit R) (c : Witness w H z) :=
  (otherPlan hc c).data hc c.npos

theorem short (hc : CompleteUnit R) (c : Witness w H z) :
    Nonempty (Cr.Short (z:=z) (primary hc c)) := by
  obtain ⟨u,e⟩ := uniform hc
  refine ⟨⟨separate hc (left c) (firstPlan hc c),u,?_,?_⟩⟩
  · intro y t
    rw [e]
    rfl
  intro y t
  rw [e]
  rfl

noncomputable def long (hc : CompleteUnit R) (c : Witness w H z) :
    Cr.Long (z:=z) (other hc c) := by
  refine ⟨separate hc (right c) (otherPlan hc c),?_⟩
  intro y i u
  change band z y (put z.Y y+z.t*u.val)
  have := mul_nonneg (le_of_lt c.t) u.property.1
  have := mul_le_mul_of_nonneg_left u.property.2 (le_of_lt c.t)
  unfold band put
  rw [if_pos i]
  grind


end Asym
