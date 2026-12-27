import RobustContinuity
import BoundaryCutFamily

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace SoftBarrier
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

/-- A one-sided contraction, uniform over all nonnegative rates, including zero.
The Wronskian derivative is the density difference times a decreasing product. -/
theorem compare (h : Trace w L K r ρ f g) (j₀ : Trace U L K r σ F G)
    (b₀ : ∀ x, Inside L x → I w x-I U x≤e) : ρ-σ≤e := by
  have hc := h.src.complete
  have k := h.src.speed.variation
  have t := j₀.src.speed.variation
  have d := ((Pr.primitive k hc).minus (Pr.primitive t hc) hc).minus (Pr.const hc e) hc
  have y := d.product (h.dF.product j₀.dF hc) hc
  have z := (h.dF.product j₀.dG hc).minus (j₀.dF.product h.dG hc) hc
  have u := rise hc (y.minus z hc) (le_refl _) (le_of_lt h.src.len) (le_refl _)
    (by
      intro x l i
      have a : Inside L x := ⟨l,i⟩
      have w₀ := mul_nonneg (h.ff x a) (mul_nonneg h.rate (j₀.gg x a))
      have w₁ := mul_nonneg (j₀.ff x a) (mul_nonneg h.rate (h.gg x a))
      have := mul_nonneg (show 0≤e-(I w x-I U x) by have := b₀ _ a; grind)
        (show 0≤f x*(r*G x)+F x*(r*g x) by grind)
      unfold flux
      grind (ematch := 0))
  have a := endpoint (le_of_lt h.src.len)
  have := mul_nonneg (show 0≤e-(I w L-I U L) by have := b₀ _ a; grind)
    (mul_nonneg (h.ff _ a) (j₀.ff _ a))
  rw [k.zero hc (le_of_lt h.src.len), t.zero hc (le_of_lt h.src.len),
      h.f0,j₀.f0,h.g0,j₀.g0,h.gL,j₀.gL] at u
  grind (ematch := 0)

#print axioms compare
end SoftBarrier
