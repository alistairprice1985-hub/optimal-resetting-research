import FineFamily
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

def shift (p : Nat → R) (z σ : R) (F : Nat → Nat → R) (k : Nat) (θ : Nat → R) :=
  fun j => (-1)*p j+(z*σ^3)*poly σ F k θ j

theorem shiftCont (p : Nat → R) (z σ : R) (F : Nat → Nat → R) (k j : Nat) :
    Scalar k (Box k) (fun θ => shift p z σ F k θ j) :=
  (Scalar.const _).add ((Scalar.const _).mul (polyCont _ _ _ _))

theorem change (m : norm (x-y)≤32*z) (v₀ : 0<z) (p₀ : 0<σ) (u : σ≤1)
    (a₀ : norm a≤4) (b₀ : norm b≤4) :
    norm ((-1)*x+(z*σ^3)*a-((-1)*y+(z*σ^3)*b))≤64*z := by
  have i:=normSub a b
  have t:=mul_pos v₀ (power_pos p₀ 3)
  have :=mul_le_mul_of_nonneg_left (DiskProof.powWeak (le_of_lt p₀) u 3) (le_of_lt v₀)
  have :=mul_le_mul_of_nonneg_left (show norm (a-b)≤8 by grind) (le_of_lt t)
  rw [show (-1)*x+(z*σ^3)*a-((-1)*y+(z*σ^3)*b)= -(x-y)+(z*σ^3)*(a-b) by grind]
  apply le_trans (triangle _ _)
  rw [minus,normMul,normPos (le_of_lt t)];grind

theorem Rows.shifted (h : Rows τ k n F) (u : Budget n k σ) (b₁ : Box k θ)
    (s : Deck (2*n) (32*z) p) (w : 0<z) :
    Deck (2*n) (64*z) (shift p z σ F k θ) := by
  refine ⟨?_,?_,?_⟩
  · intro j i;rw [shift,s.1 j i,h.stop u.positive j (by omega)];grind
  · have a:=change s.2.init w u.pos u.under (h.magRow u b₁ 0)
      (b:=0) (by rw [normPos (le_refl _)];grind)
    rw [show (-1:R)*0+z*σ^3*0=0 by grind] at a
    exact a
  intro j;exact change (s.2.diff j) w u.pos u.under (h.magRow u b₁ _) (h.magRow u b₁ _)
#print axioms Rows.shifted
end Fine

end Optical.Taper
