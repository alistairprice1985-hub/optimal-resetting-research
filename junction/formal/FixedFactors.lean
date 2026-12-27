import FixedScale
import PrismPlane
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



open Witness (Size)
variable {z₄ z₅ z₆ : C R} {u₀ s₀ v₀ w₀' x₀ y₀ t₀ : R}

theorem fixedProduct (p : Size A 100 u₀ z₀) (u : Size A 100 s₀ z₁)
    (v : Size A 100 v₀ z₂) (w : Size A 100 w₀' z₃)
    (x : Size A 2 x₀ z₄) (y : Size A 2 y₀ z₅) (l : Size A 1 t₀ z₆)
    (b : 1≤A) :
    Size A 105 (u₀+s₀*x₀+v₀*y₀+w₀'*(t₀*x₀*y₀))
      (z₀+z₁*z₄+z₂*z₅+z₃*(z₆*z₄*z₅)) := by
  have e : Size A 102 (u₀+s₀*x₀+v₀*y₀) (z₀+z₁*z₄+z₂*z₅) :=
    addSize (addSize (raiseSize p b (by omega)) (u.mul x)) (v.mul y)
  exact addSize (raiseSize e b (by omega)) (w.mul ((l.mul x).mul y))

theorem levelPrice (h : Size A 105 (M-X) z₀) (big : 16≤A)
    (low : X≤L) (pay : 4*(L-X)≤M-X) :
    Size A 106 (M-L) (z₀+real (X-L)) := by
  have sign : 0≤L-X := by grind
  have s : mag (real (X-L))≤L-X := sq_le sign (by rw [magSq]; simp; grind)
  have b : 1≤A^105 := by
    have t := High.pow_mono (show 1≤A by grind) (show 0≤105 by omega)
    rw [Semiring.pow_zero] at t; exact t
  have cost := mul_le_mul_of_nonneg_left (show M-X+(L-X)≤A*(M-L) by
    have := mul_nonneg (show 0≤A-16 by grind) (show 0≤M-L by grind)
    grind) (show 0≤A^105 by grind)
  have t := mul_le_mul_of_nonneg_right b sign
  have := magAdd z₀ (real (X-L))
  unfold Size at *
  rw [show 106=105+1 by omega,Semiring.pow_succ]
  grind

#print axioms fixedProduct
#print axioms levelPrice

end Prism
