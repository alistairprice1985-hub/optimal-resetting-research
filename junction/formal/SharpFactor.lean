import FixedTaperCover
import ContactScale
import ContactCancel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

theorem factorCap (l : patch y) (m : 1<x) (small : a≤2)
    (u : 1≤a) (b : s≤2) (c : h≤2) (j : B*r=x^2-1)
    (e : x*z=x+a-1) (f : base x v w=z*base x s h) :
    bottom y x v w ≤ 4*B*r := by
  have f₀ : 0≤z:=(mul_le_mul_iff_of_pos_left (show 0<x by grind)).mp (by grind)
  have i : 0≤x-1:=by grind
  have :=mul_le_mul_of_nonneg_left c i
  have :=mul_le_mul_of_nonneg_left (show base x s h≤2*x by unfold base;grind) f₀
  have u₁ : base x v w≤2*(x+1):=by grind (ematch := 0)
  unfold patch at l
  have :=normSides y
  have :=mul_le_mul_of_nonneg_right u₁ (show 0≤1+y by grind)
  have :=mul_le_mul_of_nonneg_left (show 1+y≤2 by grind) (show 0≤2*(x+1) by grind)
  have :=mul_le_mul_of_nonneg_left (show base x v w*(1+y)≤4*(x+1) by grind) i
  unfold bottom;grind (ematch := 0)

def TwoSided (Z B d t:R) (n:Nat) (τ:Nat→R) (M:R→R):=
  ∀y,patch y →
    B*t*chain τ n y≤768*(Z*M (rate t d y)-B) ∧
    Z*M (rate t d y)-B≤8*B*t*(13+32*(n:R))*chain τ n y

#print axioms factorCap

end Optical.Taper.Fixed
