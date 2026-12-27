import FineTune
import FineIncreasing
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
open Arbor Prism.JunctionLink
variable {P Q : (Nat → R) → Prop} {U : (Nat → R) → Nat → R}
variable {H₀ H₁ : (Nat → R) → R}

theorem collect (coord : ∀ i,i<m → Scalar k P (fun θ => U θ i))
    (a : P θ) (p : 0<ε) :
    ∃ d,0<d ∧ ∀ Y,P Y → Near k d θ Y → Near m ε (U θ) (U Y) := by
  induction m with
  | zero => exact ⟨ε,p,by intro Y b t i j;omega⟩
  | succ m ih =>
    obtain ⟨d,u,v⟩ := ih (fun i j => coord i (by omega))
    obtain ⟨c,t,w⟩ := coord m (by omega) θ a ε p
    obtain ⟨r,rp,s,j⟩ := minDelta u t
    refine ⟨r,rp,?_⟩
    intro Y b h i q
    by_cases l : i=m
    · subst i; exact w Y b (h.mono j)
    exact v Y b (h.mono s) i (by omega)

theorem via (g : Scalar m Q H₀) (coord : ∀ i,i<m → Scalar k P (fun θ => U θ i))
    (h : ∀ θ,P θ → Q (U θ)) : Scalar k P (fun θ => H₀ (U θ)) := by
  intro X a e p
  obtain ⟨d,u,v⟩ := g _ (h X a) e p
  obtain ⟨r,s,t⟩ := collect coord a u
  exact ⟨r,s,fun Y b k => v _ (h Y b) (t Y b k)⟩

theorem same (g : Scalar k P H₀) (h : ∀ θ,P θ → H₀ θ=H₁ θ) :
    Scalar k P H₁ := by
  intro X a e p
  obtain ⟨d,u,v⟩:=g X a e p
  refine ⟨d,u,?_⟩
  intro Y b l
  rw [←h X a,←h Y b]
  exact v Y b l

def costDifference (b B : R) (f : R → R) (x : R) := x*(b*f x-B)

variable {u₀ u₁ u₂ : R → R} {L₁ L₂ : R}
theorem monotone (hc : CompleteUnit R) (p : 0<b) (B:R) (med : Medium u₀ u₁ u₂ b c L₁ L₂ K)
    (obj : ∀ r,0≤r → Short.RI.Mean u₀ u₁ u₂ b c L₁ L₂ r (f r)) :
    Slide (costDifference b B f) B := by
  intro x y l m
  have :=mul_le_mul_of_nonneg_left
    (incMean hc med (fun r i => obj r (le_of_lt i)) l m) (le_of_lt p)
  unfold costDifference;grind

theorem differentiable {hc : CompleteUnit R} {med : Medium u₀ u₁ u₂ b c L₁ L₂ K}
    (obj : Result med hc f) (b B:R) : ∃ g,Short.D (costDifference b B f) g := by
  obtain ⟨F,u,h⟩:=obj.smooth
  obtain ⟨p,q,a₀,d₀⟩:=u.diff
  have v : Short.D f (fun r => (F r).d) := ⟨p,q,a₀,by
    intro x hx
    rw [h _ hx]
    exact d₀ x hx⟩
  exact ⟨_,Short.D.id.mul (((Short.D.const b).mul v).sub (Short.D.const B))⟩
#print axioms monotone
#print axioms differentiable

end Fine

end Optical.Taper
