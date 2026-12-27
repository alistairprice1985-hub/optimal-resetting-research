import HeightBalanced
import FixedMass

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon.Height
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p a b c d e x y z Z r t s w v A B K D H L M q u δ : R} {n i j k : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R} {τ : Nat → R}
variable {P S V W X Y : R → Jet R} {U₀ V₀ W₀ X₀ Y₀ : Jet R}

/-- The cost of all stationary rates weakly beyond a low nonascending point.
    The height M is measured from the no-reset path contribution. -/
theorem afterLow (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (pc : 0<b*c) (xd : 0<d) (xe : 0<e) (du : d≤1) (eu : e≤1)
    (ml : I w₁ d+c*I w₂ e≤M)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (hp₀ : 0<r) (edge : ∀i,i<n → r≤τ i)
    (lev : 0≤g.meanTable hc 1 r)
    (low : g.meanTable hc 0 r≤I (I w₀) 1+M) :
    b*c*(n:R)^4≤10^40*(b*c+M*d*e) := by
  have m₁ : 0<I w₁ d :=
    (show Short.RI.Segment w₁ d K from ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩).massPositive
  have m₂ : 0<I w₂ e :=
    (show Short.RI.Segment w₂ e K from ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩).massPositive
  have u := mul_pos g.lengths.2.1 m₂
  have cost := mul_pos (mul_pos (show 0<M by grind) xd) xe
  by_cases a₁ : 64*e*M≤b*c*I w₁ d
  · by_cases a₂ : 64*d*M≤b*c*I w₂ e
    · have := cutoff hc g pc xd xe ml a₁ a₂ roots hp₀ edge lev low
      grind
    have p := massUpper hc g (mul_pos xe m₂) (Or.inr ⟨xe,eu,le_refl _⟩) roots
    have h := mul_le_mul_of_nonneg_left p (le_of_lt pc)
    have q := mul_le_mul_of_nonneg_right
      (show b*c*I w₂ e≤64*d*M by grind) (le_of_lt xe)
    grind
  have p := massUpper hc g (mul_pos xd m₁) (Or.inl ⟨xd,du,le_refl _⟩) roots
  have h := mul_le_mul_of_nonneg_left p (le_of_lt pc)
  have q := mul_le_mul_of_nonneg_right
    (show b*c*I w₁ d≤64*e*M by grind) (le_of_lt xd)
  grind

#print axioms afterLow

end Prism.Horizon.Height
