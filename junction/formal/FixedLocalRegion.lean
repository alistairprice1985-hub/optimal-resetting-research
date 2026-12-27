import FixedLocalRead
import FixedFactory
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

open Prism.JunctionLink Arbor

/-- All marks are genuine local minima at the same level.
No assertion about smaller values outside the interval is required. -/
def Region (mode : Boundary.Design R) (hc : CompleteUnit R) (b c L₁ L₂ K Z B x y : R)
    (qs : List R) :=
  ∃ w v : R → R, mode.accepts w ∧ mode.accepts v ∧
    ∃ g : Medium flat w v b c L₁ L₂ K,
      ∀ r,x<r → r<y → Floor Z B (physicalMean g hc) r (r∈qs)

theorem region (hc : CompleteUnit R)
    (kp : 1≤K) (i : 0<b) (j : 0<c) (unit : b+c=1) (xp : 0<x)
    (A : EndArm G₀ κ₁ L₁ B K e₀ mode) (D : EndArm G₀ κ₂ L₂ B K e₀ mode)
    (p₀ : Deck (2*n) (64*z) p) (l₀ : Deck (2*n) (64*z) l)
    (means : ∀ r,0≤r → Mean flat (A.speed p) (D.speed l) b c L₁ L₂ r (M₀ r))
    {qs : List R} (floor : ∀ r,x<r → r<y → Floor Z B M₀ r (Marks d t n τ r))
    (w : ∀ r,r∈qs ↔ Marks d t n τ r) : Region mode hc b c L₁ L₂ K Z B x y qs := by
  have s₁:=A.seg p p₀
  have s₂:=D.seg l l₀
  let g : Medium flat (A.speed p) (D.speed l) b c L₁ L₂ K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,j,unit,le_of_lt s₁.len,le_of_lt s₂.len⟩
  refine ⟨_,_,A.member p p₀,D.member l l₀,g,?_⟩
  intro r u v
  have p:=le_of_lt (lt_trans xp u)
  have h:=((canonical hc g).spatial _ p _).mp (means r p)
  unfold Floor
  rw [←h,w r]
  exact floor r u v

#print axioms region

end Optical.Taper.Fixed
