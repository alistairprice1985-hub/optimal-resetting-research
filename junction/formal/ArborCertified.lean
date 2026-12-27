import ArborSolution
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Bridge DiskProof
variable {w₀ w₁ w₂ : R → R} {φ : R → R} {ν τ : Nat → R}

/-- Normalized derivative table, uniquely determined at positive rates. -/
noncomputable def Medium.meanTable (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) :
    Table R := Classical.choose (g.solution hc)

theorem Medium.solved (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) :
    Solution w₀ w₁ w₂ b c d e K (g.meanTable hc) :=
  Classical.choose_spec (g.solution hc)

theorem Medium.bound (g : Medium w₀ w₁ w₂ b c d e K) : 1≤K :=
  le_trans (g.floor.1.floor 0 ⟨le_refl _,zero_le_one⟩) (g.ceiling.1 0 ⟨le_refl _,zero_le_one⟩)

/-- The graph supplies the mean, its derivatives and the survival transform.
    The remaining hypotheses concern transfer and spectral representations,
    rate estimates and the two branches of the complex count. -/
theorem certified (hc : CompleteUnit R) (ha : 12800≤A) (hd : 1≤D)
    (g : Medium w₀ w₁ w₂ b c d e K)
    (s : SpectrumData K ν φ)
    (path : ∀ r, 0<r → AxisData w₀ w₁ w₂ b c d e K (g.meanTable hc) r (φ r))
    (roots : Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ)
    (input : ∀ [Euclidean R], ∀ r Z, 0<r → 1≤K*r → r≤384 → 2*φ r=3 →
      Z^2=K*r → 1≤Z → Crossing w₁ w₂ b c d e r K Z A D (g.meanTable hc) n) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 :=
  full hc g.bound ha hd (g.solved hc).1 s path ((g.solved hc).2 (n+1)) roots input

#print axioms certified
#print axioms Medium.solved

end Arbor
