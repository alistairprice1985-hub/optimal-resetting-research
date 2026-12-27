import FixedReadout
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
variable (hc : CompleteUnit R) (hb : 0<b) (hl : 0<c) (unit : b+c=1)
    (path : Path b c (kernel hc σ) (kernel hc (regSuffix σ (le_of_lt hb) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)

include hc hb hl unit path id

theorem readReverse (A : ShortArm G₀ κ₁ L₁ B K e₀ mode)
    (D : LongArm G₀ κ₂ L₂ B K e₀ q mode)
    (p₀ : Deck (2*n) (64*z) p) (l₀ : Deck (2*n) (64*z) l)
    (ap : 0<a) (gp : 0<g) (bp : 0<B) (qp : 0<q) (qg : 1≤2*g*q)
    (u : b*c*g*κ₁=1) (v : b*a*κ₂=1) :
    ∃ M : R → R, (∀ r,0≤r → Mean w₀ (D.speed l) (A.speed p) b c L₂ L₁ r (M r)) ∧
      Receipt true b c a g B C₀ S₀ Y₀ (A.Y p) (D.Y l) M := by
  let F := A.solver p p₀
  let Q := D.solver l l₀
  let M := Short.val (Short.profile P₀ T₀ V₀ W₀ Q.model.X F.model.X)
  refine ⟨M,fun r hr => solution Q F hc (le_of_lt hb) hl unit path id hr,
    armNonneg A.toEndArm p₀,armNonneg D.toEndArm l₀,?_,?_⟩
  · have e : (F.model.X 0).v=(A.seg p p₀).mass := F.atZero
    have t : (Q.model.X 0).v=(D.seg l l₀).mass := Q.atZero
    have y := id.mean.growing 0 (le_refl _)
    rw [id.regOrigin hc path.full] at y
    have j := massCharge hb ap gp bp qp qg D.kp v (D.mass l l₀)
    have w := mul_pos hl (A.seg p p₀).massPositive
    have i := mul_nonneg (le_of_lt (mul_pos (mul_pos hb ap) gp))
      (show 0≤I (I w₀) 1+c*(A.seg p p₀).mass by grind)
    unfold M
    rw [id.regZero hc path,e,t]
    grind (ematch := 0)
  intro r hr
  exact reverseCharges a g b c κ₁ κ₂ (M r) r _ _ _ _ _ _ (A.Y p r) (D.Y l r)
    (readMean hl hb id hr Q.model.X F.model.X) u v (A.report p p₀ r) (D.report l l₀ r)

#print axioms readReverse


end Optical.Taper.Fixed
