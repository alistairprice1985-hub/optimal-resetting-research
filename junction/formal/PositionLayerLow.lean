import PositionLayer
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

variable (p : Scales k a B q N Z) (fit : 4*a≤L)
  (o : Trace (layer Z N B a K k θ) L K r ρ f g)
include p fit o

theorem layerLow (l : Quiet Z B k θ r) (v : 0<D) (db : D≤a)
    (j : D=a ∨ B*r*D^2=1) (s : B*r*D^2≤1) : B*D≤3*ρ := by
  have h (x:R) (m : D≤x) (t : x≤D+D) : layer Z N B a K k θ x=B := by
    rw [core (by grind : x≤2*a)]
    exact p.quiet l v j s o.rate m (by grind)
  have := patch o v (le_of_lt v) (by grind) p.kp h
  have := mul_le_mul_of_nonneg_right s (le_of_lt o.positive)
  grind

theorem layerReserve : K*a≤5*ρ ∨ 1≤5*r*a*ρ :=
  reservoir o p.left fit (fun _ i _ => tail p (by have :=p.left;grind))

/-- Both the initial portion and the terminal reservoir are useful. -/
theorem layerBoth (l : Quiet Z B k θ r) (s : B*r*a^2≤1) :
    B*a≤3*ρ ∧ (K*a≤5*ρ ∨ 1≤5*r*a*ρ) :=
  ⟨layerLow p fit o l p.left (le_refl _) (.inl rfl) s,layerReserve p fit o⟩

#print axioms layerBoth

end Position
