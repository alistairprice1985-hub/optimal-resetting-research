import FixedEnd
import TaperSetup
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

/-- Scale the two linear terms independently. The response variable on
each arm is the input flux divided by the corresponding optical scale. -/
theorem readCharges (a g b c κ η m r C U V W x y i j : R)
    (h : b*r*m=b*(C-1)+poly U V W (b*x) (b*c*y))
    (u : b*g*κ=1) (v : b*c*a*η=1)
    (e : κ*i=x) (f : η*j=y) :
    b*a*g*r*m=b*a*g*(C-1)+poly (a*U) (g*V) W i j := by
  have s : g*(b*x)=i := by rw [←e];grind
  have t : a*(b*c*y)=j := by rw [←f];grind
  have p := congrArg (fun z => a*g*z) h
  dsimp only at p
  rw [←s,←t]
  unfold poly at *
  grind

theorem reverseCharges (a g b c κ η m r C U V W x y i j : R)
    (h : b*r*m=b*(C-1)+poly U V W (b*x) (b*c*y))
    (u : b*c*g*κ=1) (v : b*a*η=1)
    (e : κ*i=y) (f : η*j=x) :
    b*a*g*r*m=b*a*g*(C-1)+poly (a*V) (g*U) W i j := by
  have t := readCharges g a b c η κ m r C U V W x y j i h v u f e
  unfold poly at *
  grind

theorem massCharge (hp : 0<b) (ap : 0<a) (gp : 0<g) (bp : 0<B)
    (_qp : 0<q) (qg : 1≤2*g*q) (_k : 0<κ) (price : b*a*κ=1)
    (h : 8*q*B*κ≤M) : B<b*a*g*M := by
  have j := mul_le_mul_of_nonneg_right qg (le_of_lt bp)
  have v := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos (mul_pos hp ap) gp))
  have := congrArg (fun z => z*(8*g*q*B)) price
  dsimp only at this
  grind

#print axioms readCharges
#print axioms reverseCharges
#print axioms massCharge

end Optical.Taper.Fixed
