import PrismFar
import BackdropMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {τ : Nat → R}

/-- Explicit fourth-power bound for every finite nondecreasing list of
    positive stationary points, with repeats certified by vanishing
    successive derivatives. Either side can use either dyadic budget. -/
theorem stationary (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (i : Allowed d K k) (i' : Allowed e K k)
    (roots : Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4 ≤ 1000000000000000*16004^12*K*(1+(k:R))^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  apply casesBound hc g.bound (show (12800:R)≤16004 by grind) (le_refl _) i i' model roots
  intro _ r Z a hr w j eq hz hd h v cut gap mode
  apply model.far hc g.bound hr w j eq hz (le_refl _) hd i' h v cut gap mode _ n
  intro S M hs hm js jm
  exact background hc g.bound model hr w j eq hz v cut gap (Witness.segment K S) M hs hm js jm

/-- Uniform version, independent of both side lengths. -/
theorem uniform (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (q : K≤(2^k)^2)
    (roots : Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4 ≤ 1000000000000000*16004^12*K*(1+(k:R))^2 :=
  stationary hc g (Or.inr q) (Or.inr q) roots

/-- Direct length budget with no dependence on side spectra. -/
theorem fixed (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (u : d≤2^k) (v : e≤2^k)
    (roots : Moments.Roots (Moments.Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4 ≤ 1000000000000000*16004^12*K*(1+(k:R))^2 :=
  stationary hc g (Or.inl u) (Or.inl v) roots

#print axioms stationary
#print axioms uniform
#print axioms fixed

end Prism
