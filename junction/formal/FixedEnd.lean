import BoundaryDisk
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

/-- A physical arm on the fixed-position optical grid. Its load Y is
    normalized by κ. The real comparison applies above e*x = 1 and
    the complex estimate holds throughout the interpolation disk. -/
structure EndArm (G : Join.Grid E₀ n z d s L ε)
    (κ ℓ B K e : R) (mode : Boundary.Design R) where
  kp : 0 < κ
  ep : 0 < e
  e1 : e ≤ 1
  speed : (Nat → R) → R → R
  seg : ∀ p, Deck (2*n) (64*z) p → Segment (speed p) ℓ K
  solver : ∀ p, ∀ hp : Deck (2*n) (64*z) p, Solver (seg p hp)
  member : ∀ p, Deck (2*n) (64*z) p → mode.accepts (speed p)
  Y : (Nat → R) → R → R
  report : ∀ p, ∀ hp : Deck (2*n) (64*z) p, ∀ r,
    κ*Y p r = r*(solver p hp).model.rho r
  scalar : ∀ r, 0 ≤ r → Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p => Y p r)
  disk : ∀ p, Deck (2*n) (64*z) p →
    Lens.Accuracy B d ℓ κ⁻¹ (Lens.reserve n) (speed p) (mask d p) (2*n+1)
  high : ∀ p, Deck (2*n) (64*z) p → ∀ x y r,
    1 ≤ x → 1 ≤ e*x → x ≤ L → 0 ≤ r → r*B=x^2-1 → x*d*(1-y)=1+y →
    (x-1)*(1+(1+y)*Taper.read p (2*n) y)-2*ε*(x-1) ≤ Y p r

theorem EndArm.Yeq (a : EndArm G₀ κ ℓ B K e mode)
    (hp : Deck (2*n) (64*z) p) (r : R) :
    a.Y p r = r*(κ⁻¹*(a.solver p hp).model.rho r) := by
  have u := congrArg (fun t=>κ⁻¹*t) (a.report p hp r)
  dsimp only at u
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel (show κ≠0 by have := a.kp;grind)] at u
  grind

structure ShortArm (G : Join.Grid E₀ n z d s L ε)
    (κ ℓ B K e : R) (mode : Boundary.Design R) extends EndArm G κ ℓ B K e mode where
  low : ∀ p, Deck (2*n) (64*z) p → ∀ x r,
    1 ≤ x → e*x ≤ 1 → 0 ≤ r → r*B=x^2-1 →
    8*e*(x^2-1) ≤ Y p r

structure LongArm (G : Join.Grid E₀ n z d s L ε)
    (κ ℓ B K e q : R) (mode : Boundary.Design R) extends EndArm G κ ℓ B K e mode where
  low : ∀ p, Deck (2*n) (64*z) p → ∀ x r,
    1 ≤ x → e*x ≤ 1 → 0 ≤ r → r*B=x^2-1 →
    (e*q*(x^2-1) ≤ 1 → 8*q*(x^2-1) ≤ Y p r) ∧
    (1 ≤ e*q*(x^2-1) → 8 ≤ e*Y p r)
  mass : ∀ p, ∀ hp : Deck (2*n) (64*z) p,
    8*q*B*κ ≤ (seg p hp).mass

#print axioms EndArm.Yeq
end Optical.Taper
