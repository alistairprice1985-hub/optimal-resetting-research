import FineMargins
import FineProject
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

open Brouwer (Box Scalar)
def Intervals (τ : Nat → R) (k : Nat) (d t b B σ : R) (M : R → R) :=
  ∀ i,i<k → Lowest (costDifference b B M)
    (rate t d (τ i-σ)) (rate t d (τ i+σ)) 0

theorem edges (u : Budget n k σ) (o : Arc (n:R) x)
    (j : 32*d≤1) (l : 0≤d) (p : 0<t) :
    0<rate t d (x-σ) ∧ rate t d (x-σ)<rate t d x ∧ rate t d x<rate t d (x+σ) := by
  have :=u.pos
  have i:=o.window u j (y:=x-σ) (le_refl _) (by grind)
  have r:=o.window u j (y:=x+σ) (by grind) (le_refl _)
  exact ⟨bandRate l p i,rateStrict p d i.1 (by grind) o.hi,
    rateStrict p d (by have :=o.lo;grind) (by grind) r.2.1⟩

variable {V₁ : (Nat → R) → R → R}
theorem meet (hc : CompleteUnit R) (g : Growth n H s D d t h B)
    (u : Budget n k σ) (a : Centres n k σ τ)
    (s₁ : ∀ θ,Box k θ → Slide (costDifference b B (V₁ θ)) B)
    (c₀ : ∀ r,0<r → Scalar k (Box k) (fun θ => costDifference b B (V₁ θ) r))
    (d₀ : ∀ θ,Box k θ → ∃ g,Short.D (costDifference b B (V₁ θ)) g)
    (signs : ∀ θ,Box k θ → Margins τ θ n k d t b B σ (V₁ θ)) :
    ∃ θ,Box k θ ∧ Intervals τ k d t b B σ (V₁ θ) := by
  have w (i) (v : i<k) := edges u (a.arc i v) g.tiny (le_of_lt g.dp) g.tp
  have l (i) (v : i<k) : 0<rate t d (τ i-σ) ∧ rate t d (τ i-σ)<rate t d (τ i+σ) :=
    ⟨(w i v).1,lt_trans (w i v).2.1 (w i v).2.2⟩
  apply tune hc g.bp l s₁ c₀ d₀
  · intro θ hθ i v off r ri rj
    have p:=lt_of_lt_of_le (l i v).1 ri
    have o:=a.arc i v
    have :=u.pos
    have ln:=(o.window u g.tiny (y:=τ i-σ) (le_refl _) (by grind)).1
    have rn:=(o.window u g.tiny (y:=τ i+σ) (by grind) (le_refl _)).2.1
    obtain ⟨y,li,r₀,e⟩:=rateClosed hc g.tp ln rn (by grind) p ri rj
    have j:=((signs θ hθ).high y (o.window u g.tiny li r₀) (a.free u v li r₀ off)).1
    rw [e] at j
    exact mul_nonneg (le_of_lt p) (by grind)
  intro θ hθ i v on₀
  have j:=(signs θ hθ).low i v on₀
  obtain ⟨pos,l₁,h₁⟩:=w i v
  refine ⟨_,le_of_lt l₁,le_of_lt h₁,?_⟩
  have :=mul_nonneg (le_of_lt (lt_trans pos l₁)) (show 0≤B-b*V₁ θ (rate t d (τ i)) by grind)
  unfold costDifference;grind (ematch := 0)
#print axioms meet

end Fine

end Optical.Taper
