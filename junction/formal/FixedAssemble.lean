import FixedMass

/-! Stationary counts for two short reflecting arms. In the unbalanced cases
    the mass bound for one arm alone pays for the count. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {b c d e K t U : R} {n : Nat}
variable {τ : Nat → R} {w₀ w₁ w₂ : R → R}

/-- Combine the two unbalanced regimes with the common-level balanced estimate. -/
theorem smallMass (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (bal : 64*d*I w₁ d≤b*c*I w₂ e → 64*c*e*I w₂ e≤b*c*I w₁ d →
      b*c*(n:R)^4≤10^25*((I w₁ d+c*I w₂ e)*d*e)) :
    b*c*(n:R)^4≤10^40*(b*c+(I w₁ d+c*I w₂ e)*d*e) := by
  have m₁ : 0<I w₁ d :=
    (show Short.RI.Segment w₁ d K from ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩).massPositive
  have m₂ : 0<I w₂ e :=
    (show Short.RI.Segment w₂ e K from ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩).massPositive
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  have bc : 0≤b*c := mul_nonneg hb (le_of_lt hl)
  have cap := mul_le_mul_of_nonneg_left (show c≤1 by grind) hb
  have u := mul_pos (mul_pos m₁ xd) xe
  have v := mul_pos (mul_pos (mul_pos hl m₂) xd) xe
  by_cases a₁ : 64*d*I w₁ d≤b*c*I w₂ e
  · by_cases a₂ : 64*c*e*I w₂ e≤b*c*I w₁ d
    · have := bal a₁ a₂
      grind
    have p := massUpper hc g (mul_pos xd m₁) (Or.inl ⟨xd,by grind,le_refl _⟩) roots
    have h := mul_le_mul_of_nonneg_left p bc
    have q := mul_le_mul_of_nonneg_right
      (show b*c*I w₁ d≤64*c*e*I w₂ e by grind) (le_of_lt xd)
    grind
  have p := massUpper hc g (mul_pos xe m₂) (Or.inr ⟨xe,by grind,le_refl _⟩) roots
  have h := mul_le_mul_of_nonneg_left p bc
  have q := mul_le_mul_of_nonneg_right
    (show b*c*I w₂ e≤64*d*I w₁ d by grind) (le_of_lt xe)
  grind

/-- Convert the mass scale to the contrast and a common arm-length bound. -/
theorem smallIdeal (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (bal : 64*d*I w₁ d≤b*c*I w₂ e → 64*c*e*I w₂ e≤b*c*I w₁ d →
      b*c*(n:R)^4≤10^25*((I w₁ d+c*I w₂ e)*d*e))
    (du : d≤U) (eu : e≤U) :
    b*c*(n:R)^4≤10^41*(b*c+K*U*d*e) := by
  have p := smallMass hc g xd xe dsmall esmall roots bal
  let u : Short.RI.Segment w₁ d K := ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
  let v : Short.RI.Segment w₂ e K := ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩
  obtain ⟨hb,hl,hunit,_,_⟩ := g.lengths
  have bc := mul_nonneg hb (le_of_lt hl)
  have hK := le_trans zero_le_one g.bound
  have h₁ : I w₁ d≤U*K := le_trans u.massBounds.2 (mul_le_mul_of_nonneg_right du hK)
  have h₂ : I w₂ e≤U*K := le_trans v.massBounds.2 (mul_le_mul_of_nonneg_right eu hK)
  have m₂ : 0<I w₂ e := v.massPositive
  have h := mul_le_mul_of_nonneg_right (show c≤1 by grind) (le_of_lt m₂)
  have l := mul_le_mul_of_nonneg_right
    (show I w₁ d+c*I w₂ e≤2*K*U by grind) (le_of_lt (mul_pos xd xe))
  have z := mul_nonneg (mul_nonneg hK (le_trans (le_of_lt xd) du)) (le_of_lt (mul_pos xd xe))
  grind

#print axioms smallMass
#print axioms smallIdeal
end Prism.Horizon
