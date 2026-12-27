import PrismPlane
import PrismDiskPath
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

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {p' s' v' w' x' y' : Map R}

theorem ModelMap.shell (p : ModelMap K P T T₁ T₂ U V p' s' v' w' x' y')
    (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3)
    (l : 1≤4096*z₀.re) (q : mag (z₀*z₀)≤9*(K*r)) (y : 2^80≤A)
    (v : 1+2*mag (z₀*z₀)≤A^2) :
    mag (plane p' s' v' w' x' y' (z₀*z₀))≤A^27 := by
  obtain ⟨a,b,c,d⟩ := p₀.disk hc k hr w j (magNN _) q y v
  have bound := fun (n : Nat) (x : C R) (h : mag x≤A^n) =>
    show Witness.Size A n 1 x by unfold Witness.Size; rw [Semiring.mul_one]; exact h
  refine totalSize (by grind) (bound _ _ (le_trans (p.basal.growth _) a)) ?_ ?_ ?_
    (p.back.bound y l v) (p.side.bound y l v) (bound _ _ (by have := magNN (z₀*z₀); grind))
  · have e := p.full.growth (z₀*z₀)
    rw [Semiring.one_mul] at e; exact bound _ _ (le_trans e b)
  · have e := p.via.growth (z₀*z₀)
    rw [Semiring.one_mul] at e; exact bound _ _ (le_trans e c)
  have e := p.both.growth (z₀*z₀)
  rw [Semiring.one_mul] at e; exact bound _ _ (le_trans e d)

end Prism
