import PositionLayerLow
import PositionLayerHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace Position
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

variable {w' g' : R → R} {Z' : Nat → R} {N ϕ ϑ ξ ζ ι κ L₁ L₂ B₁ B₂ a₁ a₂ τ : R}

/-- Two different base densities, tuned so that their frequency
windows agree. The final inequality gives enough mass at rate zero. -/
structure Plan (b c L₁ L₂ K T a₁ a₂ B₁ B₂ A : R) : Prop where
  bp : 0<b
  cp : 0<c
  unit : b+c=1
  left : 0<a₁
  right : 0<a₂
  less : 4*a₁≤L₁
  more : 4*a₂≤L₂
  tiny : a₁≤b*c
  slim : a₂≤b*c
  bp₁ : 1≤B₁
  bp₂ : 1≤B₂
  cap₁ : B₁≤K
  cap₂ : B₂≤K
  link₁ : B₁*a₁^2=T
  link₂ : B₂*a₂^2=T
  level : a₁*a₂*A=b*c*T
  cover : A≤c*K*a₁ ∨ A≤c*K*a₂

variable (p : Scales k a₁ B₁ q N Z) (u : Scales k a₂ B₂ q N Z')
include p u

theorem same (eq : B₁*a₁^2=B₂*a₂^2) (i : Nat) :
    B₁*(Z i)^2=B₂*(Z' i)^2 := by
  induction i with
  | zero =>rw [p.start,u.start,eq]
  | succ i h =>
    rw [←p.ratio i,←u.ratio i] at h
    have d:=psq (show 0<4*N by have :=p.np;grind)
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left d).mp <;> grind (ematch := 0)

theorem sameQuiet (eq : B₁*a₁^2=B₂*a₂^2) (s : Quiet Z B₁ k θ r) :
    Quiet Z' B₂ k θ r := by
  intro i l h
  apply s i l
  unfold Within level at h ⊢
  rw [same p u eq i,same p u eq (i+1)]
  exact h

theorem sameSample (eq : B₁*a₁^2=B₂*a₂^2) (h : 4*B₁*r*N*(Z i)^2=1) :
    4*B₂*r*N*(Z' i)^2=1 := by
  have := congrArg (fun e:R => 4*r*N*e) (same p u eq i)
  grind (ematch := 0)

#print axioms sameSample

end Position
