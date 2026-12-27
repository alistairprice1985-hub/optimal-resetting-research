import FixedEnd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

/-- Geometry, attenuation, and cost conditions common to both arms.
    When e = 1 positive rates all use the high comparison and no upper
    restriction on the retained core width is needed beyond room. -/
structure EndSetup (G : Join.Grid E₀ n z d s L ε) (κ ℓ B e : R) : Prop where
  ep : 0 < e
  top : e ≤ 1
  scale : 1 ≤ 2*κ
  room : e ≤ 128*(κ*ℓ-(E₀ (2*s)-1))
  core : 128*(E₀ (2*s)-1) ≤ e ∨ e = 1
  floor : 16 ≤ B*(E₀ (-2*s))^2
  cells : 120*(n:R)*d ≤ s
  small : 32*d ≤ 1
  base : 80 ≤ B*d^2
  span : 1 ≤ e*L
  wide : 2 ≤ d*L
  tiny : ε*2^(120*n) ≤ 1

def EndProduction (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Euclidean R] : Prop :=
  ∀ {E₀ : R → R} {n : Nat} {z d s L ε κ ℓ B K e : R}
    {G : Join.Grid E₀ n z d s L ε}, CompleteUnit R →
    EndSetup G κ ℓ B e → ∀ mode : Boundary.Design R,
      (8192*B*κ^2 ≤ K → Nonempty (ShortArm G κ ℓ B K e mode)) ∧
      (∀ q, 1 ≤ q → 8192*q*B*κ^2 ≤ e*K → Nonempty (LongArm G κ ℓ B K e q mode))

#print axioms EndProduction
end Optical.Taper
