import FixedFactory
import FixedTaper
import FixedEndMain
import FixedLong
import FixedShort
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

theorem build (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Euclidean R] : Producer R := by
  intro E₀ rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b c δ q J₀ Jc C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀ τ
  intro hc exp u path unit id nodes twice qp qg
  exact prepare hc exp u path unit id nodes twice qp qg

theorem fixedInterval (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (cp : 0<c) (unit : b+c=1)
    (fr : Frame E₀ rev n b c L₁ L₂ K) (dim : n=2*m) (pos : 1≤m) :
    ∃ x y Z B, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) →
        ∀ mode : Boundary.Design R, Exact mode hc b c L₁ L₂ K Z B qs :=
  frameUse hc exp (build R) (endProduction R) kp cp unit fr dim pos

#print axioms build
#print axioms fixedInterval

end Optical.Taper.Fixed
