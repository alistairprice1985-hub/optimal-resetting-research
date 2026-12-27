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
/-- At a full trough the flux is bounded by mass to the left plus the
    reciprocal of the test length times the rate. -/
theorem top (p : Trace w L K r ρ f g) (h : 0<B) (u₀ : 0<u) (n₀ : 5≤N) (fit : N*u≤L)
    (cal : 4*B*r*N*u^2=1)
    (low : ∀ x, 5*u≤x → x≤N*u → N*w x=B)
    (left : ∀ x, 0≤x → x≤5*u → w x≤B) : ρ≤10*B*u := by
  have l : 5*u≤N*u := mul_le_mul_of_nonneg_right n₀ (le_of_lt u₀)
  have j : Inside L (N*u) := ⟨by grind,fit⟩
  have k : 0<N := by grind
  have a := p.gRange (le_refl _) (show 0≤5*u by grind) (le_trans l fit)
    left
  rw [p.g0] at a
  have c₀ : g (5*u)-g (N*u)≤B*u := by
    have z := p.gRange (show 0≤5*u by grind) l fit (C:=w (5*u))
      (fun x i h => (mul_le_mul_iff_of_pos_left k).mp
        (by rw [low x i h,low _ (le_refl _) l];exact le_refl _))
    have y := mul_le_mul_of_nonneg_left z (le_of_lt k)
    apply (mul_le_mul_iff_of_pos_left k).mp
    have := congrArg (fun t:R => (N*u-5*u)*t) (low _ (le_refl _) l)
    have := mul_pos h u₀; grind
  have b₀ : g (N*u)≤4*B*u := by
    have v := (p.fRange j).1
    have z := mul_le_mul_of_nonneg_left (show N*u*r*g (N*u)≤1 by
      have := p.ff _ j; grind) (le_of_lt (mul_pos h u₀))
    have := congrArg (fun t:R => t*g (N*u)) cal; grind
  grind


theorem layerHigh (p : Scales k a B q N Z) (fit : 4*a≤L)
    (o : Trace (layer Z N B a K k θ) L K r ρ f g)
    (l : i<k) (t : Brouwer.Box k θ) (y : θ i=1)
    (h : 4*B*r*N*(Z (i+1))^2=1) : ρ≤10*B*Z (i+1) := by
  have :=p.bound i;have :=p.ratio i;have :=p.left
  have z :=p.big
  have e:=mul_le_mul_of_nonneg_right (show 5≤N by grind) (le_of_lt (p.pos (i+1)))
  apply top o p.kp (p.pos (i+1)) (by grind) (by grind) h
  · intro x j m
    rw [core (by grind : x≤2*a)]
    exact p.hollow l y j m
  intro x _ m
  rw [core (by grind : x≤2*a)]
  exact (p.box t x).2

#print axioms layerHigh

end Position
