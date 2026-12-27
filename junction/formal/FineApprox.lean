import FineFamily
import FixCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Brouwer (Box Scalar)
variable {F : Nat → Nat → R}

theorem feeError (p₀ : 0<σ) (t₀ : (k:R)*σ^4≤1)
    (v : norm a≤b) (h : norm c≤(k:R)*b) :
    norm (a+(-σ^4)*c)≤2*b := by
  have u:=le_of_lt (power_pos p₀ 4)
  have i:=le_trans (normNN _) v
  have :=mul_le_mul_of_nonneg_right t₀ i
  have :=mul_le_mul_of_nonneg_left h u
  apply le_trans (triangle _ _)
  rw [normMul,minus,normPos u];grind

theorem Rows.error (h : Rows τ k n F) (u : Budget n k σ) (a : Box k θ)
    (r : norm y≤1) :
    32*σ^3*norm (read (poly σ F k θ) (2*n) y-swing σ τ k θ y)≤norm (y^n) := by
  rw [readPadded (h.stop u.positive) (by omega)]
  unfold poly
  have b:=unitData (R:=R) u.positive
  let q:=fun i => read (F i) n y
  let l:=fun i => basis τ k i y
  have e:=weighted (l:=fun i => q i-l i) a (fun i _ => h.bound i y r)
  rw [←errorId θ q l] at e
  have j:=feeError u.pos u.fee (h.bound k y r) e
  have v:=mul_le_mul_of_nonneg_left j
    (show 0≤32*σ^3 by have :=power_pos u.pos 3;grind)
  have z:=mul_le_mul_of_nonneg_right u.cost (normNN (y^n))
  unfold swing
  rw [readAdd,readAdd,readScale,readScale,b.2.2,sumRead]
  rw [show read (F k) n y+2*σ^6*1+ -σ^4*total k (fun i => θ i*read (F i) n y)-
      (basis τ k k y+2*σ^6+ -σ^4*total k (fun i => θ i*basis τ k i y))=
      (read (F k) n y-basis τ k k y)+(-σ^4)*
      (total k (fun i => θ i*q i)-total k (fun i => θ i*l i)) by unfold q l;grind]
  grind (ematch := 0)
#print axioms Rows.error
end Fine

end Optical.Taper
