import FixedTaperData

/-! Pointwise transfer of the ideal comparison to the actual path.
The same positive scaling multiplies the baseline and the price of
the active correction. The two finite-load errors are left untouched. -/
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

variable {I J R₀ H₁ H₂ U C₁ V₁ A₃ F₀ V₀' A₄ X₁ : R}

theorem moveBase (w : x*R₀=x+a-1) (sum : a+g=2)
    (i : base x C₁ A₃=R₀*base x F₀ A₄)
    (j : V₁-g=R₀*(V₀'-1)) (z : B*r=x^2-1) (l : b*a*g*(X₁-1)=R₀*(b*r*A))
    (U : R) :
    b*a*g*(X₁-1)+poly C₁ V₁ A₃ U (x-1)-B*r =
      R₀*(b*r*A+poly F₀ V₀' A₄ U (x-1)-B*r) := by
  have pol (s v t : R) : poly s v t U (x-1)=base x s t*U+v*(x-1) := by
    unfold poly base;grind (ematch := 0)
  rw [pol,pol,i,l,z]
  grind (ematch := 0)

theorem fixedLedger (k : x*z=1) (u : B*t*d^2=1) (w : B*r=x^2-1)
    (i : I=b*t*d^2*A*(1+z)+firstPart z A₄ F₀+z*V₀'-(1+z))
    (j : J*((1+y)*firstPart z A₄ F₀)=I)
    (v₀ : 0<bottom y x C₁ A₃)
    (m₀ : b*a*g*r*M=b*a*g*(X₁-1)+poly C₁ V₁ A₃ H₁ H₂)
    (q : x*R₀=x+a-1) (s : a+g=2)
    (l : base x C₁ A₃=R₀*base x F₀ A₄)
    (v : V₁-g=R₀*(V₀'-1)) (o : a*g*(X₁-1)=R₀*(r*A)) (U : R) :
    r*(b*a*g*M-B)=bottom y x C₁ A₃*
      (J+error y x C₁ V₁ A₃ ((x-1)*(1+(1+y)*U)) H₁ H₂+U) := by
  have id := ledgerIdeal k u w i y U
  have z₀ : bottom y x F₀ A₄*J=(x-1)*x*I := by
    unfold bottom;rw [←ledgerFactor k,←j];grind (ematch := 0)
  have h:=moveBase q s l v w (b:=b) (A:=A) (X₁:=X₁) (by grind (ematch := 0))
    ((x-1)*(1+(1+y)*U))
  have bot : bottom y x C₁ A₃=R₀*bottom y x F₀ A₄ := by unfold bottom;rw [l];grind (ematch := 0)
  rw [←id,←z₀] at h
  have e:=errorEq v₀ V₁ ((x-1)*(1+(1+y)*U)) H₁ H₂
  unfold change at e
  rw [←Semiring.left_distrib (bottom y x F₀ A₄),←Semiring.mul_assoc R₀,←bot] at h
  clear i j k u w q s l v o bot id z₀
  grind (ematch := 0)

end Optical.Taper.Fixed
