import RegOccExpected
import RegCutoff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI.Occ
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
variable {bnd : R}
variable {F G U : Obs R}
variable {P : R → Obs R → R} {B : R}

/-- The speed may have jumps. For these three speeds the law-invariant
mean is given by the solution of the Y equations on the whole rate axis.
The sharp sufficient inequality is inclusive and can use either segment.
No regularity of the family of probability laws in the reset rate is
assumed. -/
theorem cutoff (hc : CompleteUnit R) (speed : Density 1 w)
    (w₁speed : Density L₁ w₁) (w₂speed : Density L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2 ≤ 4*(b^2+c^2) ∨ 9*K₂*L₂^2 ≤ 4*(b^2+c^2)) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      (∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v) ∧
      ∀ r, 0 ≤ r → ∀ P, Law w w₁ w₂ b c L₁ L₂ r P → ∀ x, Expected P x ↔ x=(M r).v := by
  obtain ⟨M,u,v,z⟩ :=
    RI.cutoff hc speed w₁speed w₂speed l₁ l₂ k₁ k₂ hb hl unit cut
  refine ⟨M,u,v,z,?_⟩
  intro r hr P l x
  exact identification hc hb (le_of_lt hl) (le_of_lt l₁) (le_of_lt l₂) l
    ((z r hr _).mpr rfl)

/-- Direct formulation entirely in terms of the mean survival integral. -/
theorem unique (hc : CompleteUnit R) (speed : Density 1 w)
    (w₁speed : Density L₁ w₁) (w₂speed : Density L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2 ≤ 2 ∨ 9*K₂*L₂^2 ≤ 2)
    (Q : R → R → Obs R → R)
    (law : ∀ r, 0 ≤ r → Law w w₁ w₂ b c L₁ L₂ r (Q r)) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Expected (Q r) x ↔ x=(M r).v := by
  have k : 2 ≤ 4*(b^2+c^2) := by
    clear cut law speed w₁speed w₂speed k₁ k₂ hc l₁ l₂ hb hl
    have := sq_nonneg (a:=b-c)
    have := congrArg (fun x => x^2) unit
    dsimp only at this
    rw [Semiring.one_pow] at this
    rw [show 4*(b^2+c^2)=2*(b+c)^2+2*(b-c)^2 by grind, this]
    grind
  obtain ⟨M,u,v,z⟩ :=
    RI.cutoff hc speed w₁speed w₂speed l₁ l₂ k₁ k₂ hb hl unit
      (cut.imp (fun t => le_trans t k) (fun t => le_trans t k))
  refine ⟨M,u,v,?_⟩
  intro r hr x
  exact identification hc hb (le_of_lt hl) (le_of_lt l₁) (le_of_lt l₂) (law r hr)
    ((z r hr _).mpr rfl)

#print axioms cutoff
#print axioms unique
end Short.RI.Occ
