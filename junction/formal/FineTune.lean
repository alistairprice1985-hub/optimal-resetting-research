import FineMinimum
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

variable {a₁ b₁ : Nat → R}

theorem tune (hc : CompleteUnit R) (q₁ : 0<B)
    (v : ∀ i,i<k → 0<a₁ i ∧ a₁ i<b₁ i)
    (s : ∀ θ,Box k θ → Slide (Ψ θ) B)
    (c₀ : ∀ r,0<r → Scalar k (Box k) (fun θ => Ψ θ r))
    (d₀ : ∀ θ,Box k θ → ∃ g,Short.D (Ψ θ) g)
    (l : ∀ θ,Box k θ → ∀ i,i<k → θ i=0 →
      ∀ r,a₁ i≤r → r≤b₁ i → 0≤Ψ θ r)
    (h : ∀ θ,Box k θ → ∀ i,i<k → θ i=1 →
      ∃ r,a₁ i≤r ∧ r≤b₁ i ∧ Ψ θ r≤0) :
    ∃ θ,Box k θ ∧ ∀ i,i<k → Lowest (Ψ θ) (a₁ i) (b₁ i) 0 := by
  have ex (θ : Nat → R) (i : Nat) : ∃ m,Box k θ → i<k →
      Lowest (Ψ θ) (a₁ i) (b₁ i) m := by
    by_cases j : Box k θ ∧ i<k
    · obtain ⟨g,u⟩:=d₀ θ j.1
      obtain ⟨p,r⟩:=v i j.2
      obtain ⟨x,a,b,e⟩:=u.minimum hc (le_of_lt p) r
      exact ⟨_,fun _ _ => ⟨x,a,b,rfl,e⟩⟩
    exact ⟨0,fun t s => False.elim (j ⟨t,s⟩)⟩
  let μ:=fun θ i => Classical.choose (ex θ i)
  have o (θ) (t : Box k θ) (i) (u : i<k) : Lowest (Ψ θ) (a₁ i) (b₁ i) (μ θ i):=
    Classical.choose_spec (ex θ i) t u
  have a : Brouwer.ContinuousOn k (Box k) (fun θ i => -μ θ i) := by
    apply Brouwer.ContinuousOn.of_coord
    intro i j
    exact (scalarMin hc (v i j).1 q₁ s c₀ (μ₀:=fun θ => μ θ i)
      (fun θ t => o θ t i j)).neg
  have lo (θ) (t : Box k θ) (i) (u : i<k) (z : θ i=0) : -μ θ i≤0 := by
    obtain ⟨x,p,r,e,_⟩:=o θ t i u
    have :=l θ t i u z x p r;grind
  have hi (θ) (t : Box k θ) (i) (u : i<k) (z : θ i=1) : 0≤ -μ θ i := by
    obtain ⟨x,p,r,e⟩:=h θ t i u z
    obtain ⟨_,_,_,_,m⟩:=o θ t i u
    have :=m x p r;grind
  obtain ⟨θ,t,m⟩:=Brouwer.miranda hc a lo hi
  refine ⟨θ,t,?_⟩
  intro i u
  have j:=m i u
  have w:=o θ t i u
  rw [show μ θ i=0 by grind] at w
  exact w
#print axioms tune
end Fine

end Optical.Taper
