import PositionMotion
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

open SoftBarrier Brouwer Ripple
variable {U₀ U₁ : (Nat → R) → R → R}

/-- Smooth different profiles on the two arms before restoring the
prescribed common depth by a simultaneous choice of parameters. -/
theorem install (design : Boundary.Design R) (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (x : 0<X) (y : 0<Y) (h : 1≤K) (d : 0<δ) (bands : Bands Z B k)
    (m : ∀ θ, Box k θ → Segment (U₀ θ) X K) (n₀ : ∀ θ, Box k θ → Segment (U₁ θ) Y K)
    (l : Lipschitz k K U₀) (j : Lipschitz k K U₁)
    (s : ∀ θ, Box k θ → ∀ f, Readout (U₀ θ) (U₁ θ) X Y K P₀ T₀ V₀ W₀ f →
      Margin Z B k q T δ θ f) :
    ∃ w v F, design.accepts w ∧ design.accepts v ∧
      Physical hc b c X Y K w v F ∧ Ridge k q F := by
  have h₀ : 0<K := by grind
  obtain ⟨H,u,c₀⟩ := Position.controlled p x y h₀
  obtain ⟨e,ep,eq⟩ := splitTol d u
  have a := primitive hc x h₀ l m
  have b₀ := primitive hc y h₀ j n₀
  obtain ⟨G,c₁,t₁⟩ := design.approximate hc x h₀ ep m (fun _ j => a.scalar j)
  obtain ⟨J,c₂,t₂⟩ := design.approximate hc y h₀ ep n₀ (fun _ j => b₀.scalar j)
  obtain ⟨Φ,f₀⟩ := Position.family p x y h m n₀
  obtain ⟨Ψ,g₀⟩ := Position.family p x y h (fun θ t => (t₁ θ t).1) (fun θ t => (t₂ θ t).1)
  have v := Position.motion u c₀ (fun θ t => (g₀ θ t).1) c₁ c₂
  have surface (θ : Nat → R) (l : Box k θ) : Surface Z B k q T θ (Ψ θ) := by
    have i := (f₀ θ l).1
    have j := (g₀ θ l).1
    have e₀ := (t₁ θ l).2.2
    have e₁ := (t₂ θ l).2.2
    refine transfer bands (s θ l _ i) j.diff (g₀ θ l).2.1 ?_
    intro r l t
    rw [←eq]
    exact ⟨c₀ i j (le_of_lt ep) e₀ e₁ l t, c₀ j i (le_of_lt ep) (reverse e₀) (reverse e₁) l t⟩
  obtain ⟨θ,l,r⟩ := tune hc bands surface v
  exact ⟨_,_,_,(t₁ θ l).2.1,(t₂ θ l).2.1,(g₀ θ l).2.2,r⟩

#print axioms install

end Position
