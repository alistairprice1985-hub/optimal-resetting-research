import FineParameters
import BoundaryInstall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}
variable {mode : Boundary.Design R}

variable {U : (Nat → R) → Nat → R}

theorem samples (hc : CompleteUnit R) (bp : 0<b) (cp : 0<c) (unit : b+c=1)
    (path : Path b c (kernel hc (uniform R))
      (kernel hc (regSuffix (uniform R) (le_of_lt bp) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (F₁ : Boundary.Shell G₀ 1 X B K b mode) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode)
    (q₁ : ∀ θ,Box k θ → Deck (2*n) (64*(t*α)) (U θ)) :
    ∃ V₁:(Nat → R) → R → R,∀ θ,Box k θ →
      Measured b c B C₀ S₀ Y₀ (F₁.Y (U θ)) (fun r => c*F₂.Y (fun _ => 0) r) (V₁ θ) ∧
      ∃ m:Arbor.Medium flat (F₁.speed (U θ)) (F₂.speed (fun _ => 0)) b c X Y K,
        Prism.JunctionLink.Result m hc (V₁ θ) ∧ Slide (costDifference b B (V₁ θ)) B ∧
        (∃ g,Short.D (costDifference b B (V₁ θ)) g) := by
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by have :=G₀.zp;grind)
  have step (θ : Nat → R) :
      ∃ M:R → R,Box k θ →
        Measured b c B C₀ S₀ Y₀ (F₁.Y (U θ)) (fun r => c*F₂.Y (fun _ => 0) r) M ∧
        ∃ m:Arbor.Medium flat (F₁.speed (U θ)) (F₂.speed (fun _ => 0)) b c X Y K,
          Prism.JunctionLink.Result m hc M ∧ Slide (costDifference b B M) B ∧
          (∃ g,Short.D (costDifference b B M) g) := by
    by_cases hθ : Box k θ
    · have q:=q₁ θ hθ
      have i:=F₁.seg _ q
      have j:=F₂.seg _ q₀
      obtain ⟨M,defn,meas⟩:=measured (H₁:=F₁.Y (U θ))
        (H₂:=fun r => c*F₂.Y (fun _ => 0) r) hc bp cp unit path id
        i j (F₁.solver _ q) (F₂.solver _ q₀) (F₁.mass q)
        (fun r _ => by rw [F₁.Yeq q];grind)
        (fun r _ => by dsimp only;rw [F₂.Yeq q₀];grind)
      have v : Inside X 0 := ⟨le_refl _,le_of_lt i.len⟩
      have u : 1≤K:=le_trans (i.speed.floor _ v) (i.upper _ v)
      have md : Arbor.Medium flat (F₁.speed (U θ)) (F₂.speed (fun _ => 0)) b c X Y K :=
        ⟨⟨uniform R,i.speed,j.speed⟩,⟨fun _ _ =>u,i.upper,j.upper⟩,le_of_lt bp,cp,
          unit,le_of_lt i.len,le_of_lt j.len⟩
      have z:=Prism.JunctionLink.ofSpatial hc md defn
      exact ⟨M,fun _ => ⟨meas,md,z,monotone hc bp B md defn,differentiable z _ _⟩⟩
    exact ⟨fun _ => 0,fun h => False.elim (hθ h)⟩
  exact ⟨fun θ => Classical.choose (step θ),fun θ => Classical.choose_spec (step θ)⟩
#print axioms samples

end Fine

end Optical.Taper
