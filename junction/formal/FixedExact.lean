import FixedPlant
import TaperSet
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
variable {qs : List R}

/-- All rates outside the selected list have strictly larger mean. -/
def Exact (mode : Boundary.Design R) (hc : CompleteUnit R) (b c L₁ L₂ K Z B : R) (qs : List R) :=
  ∃ w v : R → R, mode.accepts w ∧ mode.accepts v ∧ ∃ g : Medium flat w v b c L₁ L₂ K,
    (∀ x, Global (physicalMean g hc) x ↔ x∈qs) ∧
    ∀ r,0≤r → B≤Z*physicalMean g hc r ∧ (B=Z*physicalMean g hc r ↔ r∈qs)

theorem Planted.exactly (hc : CompleteUnit R)
    (j : Planted mode b c L₁ L₂ K Z B d t n τ) (kp : 1≤K)
    (i : 0<b) (l : 0<c) (zpos : 0<Z) (u : b+c=1)
    (a : ∃ x,x∈qs) (s : ∀ x,x∈qs → 0≤x)
    (w : ∀ r,r∈qs ↔ Marks d t n τ r) :
    Exact mode hc b c L₁ L₂ K Z B qs := by
  obtain ⟨v₁,v₂,s₁,s₂,a₁,a₂,M,r,h⟩:=j
  let g : Medium flat v₁ v₂ b c L₁ L₂ K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,l,u,le_of_lt s₁.len,le_of_lt s₂.len⟩
  have q:=canonical hc g
  have z (x : R) (p : 0≤x) : Floor Z B (physicalMean g hc) x (x∈qs) := by
    have e:=(q.spatial _ p _).mp (r x p)
    unfold Floor
    rw [←e,w x]
    exact h x p
  exact ⟨v₁,v₂,a₁,a₂,g,exactSet zpos a s z,z⟩


#print axioms Planted.exactly
end Optical.Taper.Fixed
