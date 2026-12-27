import BrouwerCube
import ShortCalculus
import TaperBook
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

open Brouwer (Box Scalar Near)
variable {Ψ : (Nat → R) → R → R} {μ₀ : (Nat → R) → R}
variable {κ₀ : (Nat → R) → Nat → R}

/-- A one-sided bound suffices for the lower envelope over an interval. -/
def Slide (f : R → R) (B : R) :=
  ∀ x y,0<x → x≤y → f x≤f y+B*(y-x)

def Lowest (f : R → R) (a b v : R) :=
  ∃ x,a≤x ∧ x≤b ∧ f x=v ∧ ∀ y,a≤y → y≤b → v≤f y

theorem minDelta (i : 0<x) (j : 0<y) : ∃ z,0<z ∧ z≤x ∧ z≤y := by
  by_cases t : x≤y
  · exact ⟨x,i,le_refl _,t⟩
  exact ⟨y,j,by grind,le_refl _⟩

theorem lowerFinite (p : 0<a) (q₁ : 0<B) (i : 0<h) (j : B*h=e) (t₀ : 0<e)
    (s : ∀ θ,Box k θ → Slide (Ψ θ) B)
    (c₀ : ∀ r,0<r → Scalar k (Box k) (fun θ => Ψ θ r)) (t : Box k θ)
    (z : ∀ r,a≤r → r≤b → x≤Ψ θ r) (n : Nat) :
    ∃ d,0<d ∧ ∀ q,Box k q → Near k d θ q →
      ∀ r,a≤r → r≤b → r≤a+(n:R)*h → x-2*e≤Ψ q r := by
  have step (m : Nat) :
      ∃ d,0<d ∧ ∀ q,Box k q → Near k d θ q →
        ∀ r,a+(m:R)*h≤r → r≤b → r≤a+(m:R)*h+h → x-2*e≤Ψ q r := by
    let u:=a+(m:R)*h
    have g : a≤u:=by unfold u;have :=mul_nonneg (cast_nn (R:=R) m) (le_of_lt i);grind
    have u₀:=lt_of_lt_of_le p g
    obtain ⟨d,l,v⟩:=c₀ u u₀ θ t e t₀
    refine ⟨d,l,?_⟩
    intro q jq y r j₁ j₂ j₃
    have :=(v q jq y).2
    have :=z u g (le_trans j₁ j₂)
    have :=s q jq u r u₀ j₁
    have :=mul_le_mul_of_nonneg_left (show r-u≤h by unfold u;grind) (le_of_lt q₁)
    grind (ematch := 0)
  induction n with
  | zero =>
    obtain ⟨d,b₀,m⟩:=step 0
    refine ⟨d,b₀,?_⟩
    intro q jq y r l u g
    apply m q jq y r _ u
    · grind
    rw [Semiring.natCast_zero];grind
  | succ n ih =>
    obtain ⟨d,l,v⟩:=ih
    obtain ⟨δ,o,r⟩:=step n
    obtain ⟨a₀,g,h₁,h₂⟩:=minDelta l o
    refine ⟨a₀,g,?_⟩
    intro q jq y t₁ k₁ k₂ k₃
    by_cases j₁ : t₁≤a+(n:R)*h
    · exact v q jq (y.mono h₁) t₁ k₁ k₂ j₁
    rw [Semiring.natCast_succ] at k₃
    exact r q jq (y.mono h₂) t₁ (by grind) k₂ (by grind)
#print axioms lowerFinite
end Fine

end Optical.Taper
