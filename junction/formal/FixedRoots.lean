import FixedBase
import FixedPair
import JunctionLinkZero
import FixedAssemble
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}



open JunctionLink
variable {f : R → R}

/-- The endpoint at zero can occur as the first global minimum.
Dropping one point is always sufficient. -/
theorem equalRoots (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (sol : Result g hc f) (opt : ∀ i,i≤n → Global f (τ i))
    (order : ∀ i j,i<j → j≤n → τ i<τ j) :
    Roots (Stationary (g.meanTable hc)) n (τ n) (fun i => τ (i+1)) ∧
      (∀ i, i<n → g.meanTable hc 0 (τ (i+1))=f (τ 0)) ∧
      f (τ 0)≤I (I w₀) 1+I w₁ d+c*I w₂ e := by
  have p := opt 0 (by omega)
  refine ⟨minimaRoots hc g sol.positive ?_ order,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := opt i hi
    exact ⟨a,τ i-1,τ i+1,by grind,by grind,fun y l _ _ => b y l⟩
  · intro i h
    have t := opt (i+1) (by omega)
    have z := lt_of_le_of_lt p.1 (order 0 (i+1) (by omega) (by omega))
    rw [←sol.positive _ z]
    exact le_antisymm (t.2 _ p.1) (p.2 _ t.1)
  rw [←sol.origin]
  exact p.2 _ (le_refl _)

#print axioms equalRoots

end Horizon
end Prism
