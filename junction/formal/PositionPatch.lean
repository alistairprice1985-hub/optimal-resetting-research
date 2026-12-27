import PositionInstall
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

/-- Lower comparison using a positive constant subinterval. -/
theorem patch (p : Trace w L K r ρ f g) (dp : 0<D)
    (u : 0≤x) (fit : x+D≤L) (ap : 0<A)
    (high : ∀ t, x≤t → t≤x+D → w t=A) :
    A*D≤ρ+A*D*(x+D)*r*ρ := by
  have j : Inside L (x+D) := ⟨by grind,fit⟩
  have a := p.dG.increment p.src.complete u (show x≤x+D by grind) fit
    (x:=-A) (y:=-(A*f (x+D))) (by
      intro t l h
      have v : Inside L t := ⟨by grind,by grind⟩
      have := mul_le_mul_of_nonneg_left (p.cap v) (le_of_lt ap)
      have := mul_le_mul_of_nonneg_left (p.downF v.1 h fit) (le_of_lt ap)
      rw [high t l h]; grind)
  have b₀ := p.downG (le_refl _) u (show x≤L by grind)
  rw [p.g0] at b₀
  have := p.gg _ j
  have := mul_le_mul_of_nonneg_left (p.fRange j).2 (le_of_lt (mul_pos ap dp))
  grind

/-- A terminal reservoir protects the low rate end independently of
the shapes of all earlier layers. -/
theorem reservoir (p : Trace w L K r ρ f g) (dp : 0<D) (fit : 4*D≤L)
    (high : ∀ t, 3*D≤t → t≤4*D → w t=K) :
    (K*D≤5*ρ ∨ 1≤5*r*D*ρ) := by
  have a := patch p dp (show 0≤3*D by grind) (by grind) p.src.bound (fun t l h=> high t l (by grind))
  by_cases z : 1≤5*r*D*ρ
  · exact .inr z
  have n := mul_le_mul_of_nonneg_left (show 5*r*D*ρ≤1 by grind)
    (le_of_lt (mul_pos p.src.bound dp))
  left
  grind

#print axioms patch
#print axioms reservoir

end Position
