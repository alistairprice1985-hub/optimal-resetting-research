import PositionBound
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace Position
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

variable {w' g' : R → R} {Z' : Nat → R} {N ϕ ϑ ξ ζ ι κ L₁ L₂ B₁ B₂ a₁ a₂ τ : R}

open SoftBarrier Brouwer
variable {Φ U₀ U₁ : (Nat → R) → R → R}

theorem narrow (p : 0<d) (v : 0<e) : ∃ r,0<r ∧ r≤d ∧ r≤e := by
  by_cases l : d≤e
  · exact ⟨d,p,le_refl _,l⟩
  exact ⟨e,v,by grind,le_refl _⟩

theorem motion (h : 0<H) (a : Control X Y K H P₀ T₀ V₀ W₀)
    (s : ∀ θ, Box k θ → Readout (U₀ θ) (U₁ θ) X Y K P₀ T₀ V₀ W₀ (Φ θ))
    (u : Bern.UniformOn k (Box k) X (fun θ => I (U₀ θ)))
    (v : Bern.UniformOn k (Box k) Y (fun θ => I (U₁ θ))) : LocalMotion k Φ := by
  intro θ p e ep
  obtain ⟨t,l,b₀⟩ := splitTol ep h
  obtain ⟨d,i,f⟩ := u θ p t l
  obtain ⟨j,w,g⟩ := v θ p t l
  obtain ⟨z,m,n₀,n₁⟩ := narrow i w
  refine ⟨z,m,?_⟩
  intro η p' r₀ r i h
  have x : nearWeight X t (U₀ θ) (U₀ η) := f η p' (r₀.mono n₀)
  have y : nearWeight Y t (U₁ θ) (U₁ η) := g η p' (r₀.mono n₁)
  rw [←b₀]
  exact ⟨a (s θ p) (s η p') (le_of_lt l) x y i (by grind),
    a (s η p') (s θ p) (le_of_lt l) (reverse x) (reverse y) i (by grind)⟩

#print axioms motion

end Position
