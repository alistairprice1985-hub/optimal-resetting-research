import FixQuarter
import TaperCancellation

/-!
# Cancellation of a parameter-dependent analytic perturbation

* FixDisk and FixAnalytic supply the Taylor remainder budget from a
  bound on the closed complex quarter disk. A step grows the supremum
  norm by at most 16, via the removable quotient and maximum principle.
  A factor 17 suffices when also charging for the extracted value.
* FixBook uses one spare level to pass pointwise continuity through
  division at a repeated node. There is no joint continuity premise.
* FixCost and FixNewton bound the full coefficient sum by twice the
  budget, including for repeated nodes.
* FixEdge and FixBalance apply Brouwer on the full edge ball, including
  the last coefficient's difference from the zero tail.
* FixChain and FixContact preserve a quantitative lower bound on the
  normalized excess and exclude all unwanted contacts within the
  window. TaperSlope connects this estimate to TaperBase.blueprint.
* SmallMap.ofDisk below connects this package to FieldData.cancel in
  TaperCancellation. Analyticity, bounds on the correction and the
  transfer-model identity must come from the chosen physical design.
-/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}
open Brouwer (Scalar ContinuousOn Supported Near)

variable {ψ : (Nat → R) → Map R}

theorem Contact.nodeInner (nt : Nodes S δ τ n) (hn : 2≤n) : 8*δ≤1 := by
  obtain ⟨j,jj⟩ : ∃ j, n=j+1+1 := ⟨n-2,by omega⟩
  have u := nt.small
  rw [jj,Semiring.natCast_succ,Semiring.natCast_succ] at u
  have := mul_nonneg nt.left (cast_nn (R:=R) j)
  grind

theorem SmallMap.ofDisk (hc : CompleteUnit R) (hn : 2≤n) (nodes : Nodes S δ τ n)
    (small : 48*e*(8:R)^n≤z)
    (ct : Pointwise (2*n) (Deck (2*n) (64*z)) patch φ)
    (anal : ∀ U, Deck (2*n) (64*z) U → ∀ w, 4*mag w≤1 → ∀ j, Germ j (ψ U) w)
    (cap : ∀ U, Deck (2*n) (64*z) U → ∀ w, 4*mag w≤1 →
      mag (ψ U w)≤e/(2:R)^(10*(n+1)))
    (agree : ∀ U, Deck (2*n) (64*z) U → ∀ y, patch y → φ U y=(ψ U (real y)).re)
    (tail : ∀ U, Deck (2*n) (64*z) U → ∀ y,S y → ¬patch y → -e≤φ U y) :
    SmallMap S δ n z e φ :=
  ⟨small,ct,bookFamily hc (Contact.nodeInner nodes hn) anal cap agree,tail⟩

theorem SmallMap.ofBudget (hc : CompleteUnit R) (hn : 2≤n) (nodes : Nodes S δ τ n)
    (small : 48*e*(8:R)^n≤z)
    (ct : Pointwise (2*n) (Deck (2*n) (64*z)) patch φ)
    (anal : ∀ U, Deck (2*n) (64*z) U → ∀ w, 4*mag w≤1 → Germ (n+4) (ψ U) w)
    (cap : ∀ U, Deck (2*n) (64*z) U → ∀ w, 4*mag w≤1 → mag (ψ U w)≤A)
    (charge : (17:R)^(n+1)*A≤e)
    (agree : ∀ U, Deck (2*n) (64*z) U → ∀ y, patch y → φ U y=(ψ U (real y)).re)
    (tail : ∀ U, Deck (2*n) (64*z) U → ∀ y,S y → ¬patch y → -e≤φ U y) :
    SmallMap S δ n z e φ := by
  refine ⟨small,ct,?_,tail⟩
  intro U u
  exact (Correction.estimate hc (Contact.nodeInner nodes hn) (anal U u) (cap U u) charge).congr
    (fun y v => (agree U u y v).symm)

#print axioms balance
#print axioms Contact.exactList
#print axioms SmallMap.ofDisk
#print axioms SmallMap.ofBudget
end Optical.Taper
