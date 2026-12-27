import LocalTaperHigh
import DepthScale
import DepthValue

/-! Quantitative depth on the interpolation window. This retains the
chain bound in FieldData.cancel through the local transfer step. -/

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

section
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.plateauDepth (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n)
    (small : SmallMap (band d₀ n) δ n (t*α) e
      (adjustment rev b c a g d t n C₀ S₀ Y₀ A₁ A₂)) :
    ∃ p, Deck (2*n) (64*(t*α)) p ∧ ∀ M₀ : R → R,
      (∀ r,0≤r → b*a*g*r*M₀ r=b*a*g*(C₀ r 1-1)+
        poly (a*first rev (S₀ r 1) (vertical b c C₀ Y₀ r))
          (g*last rev (S₀ r 1) (vertical b c C₀ Y₀ r))
          (joint b c S₀ Y₀ r) (A₁ p r) (A₂ r)) →
      ∀ y, band d₀ n y →
        Floor (b*a*g) B M₀ (rate t d y) (∃ i,i<n ∧ y=τ i) ∧
        (patch y → B*t*chain τ n y≤768*(b*a*g*M₀ (rate t d y)-B)) := by
  have w:=u₀.shrink nodes.left nodes.small
  obtain ⟨p,r,k⟩:=m.cancel w hc u₀.growth.dim (u₀.nodes nodes) twice small
  refine ⟨p,r,?_⟩
  intro M₀ z y v
  have pos:=u₀.positive path v
  have o:=insideAxis u₀.dp (u₀.bandIn v)
  have j :=o.positive u₀.energy (lt_of_lt_of_le zero_lt_one u₀.base)
  obtain ⟨_,u,t₁,t₂,t₃,t₄⟩:=tab y v
  have e := fixedLedger (x:=axis d y) (z:=skew d y) (a:=a) (g:=g) (b:=b)
    (C₁:=active rev b c a C₀ S₀ Y₀ (rate t d y))
    (V₁:=passive rev b c g C₀ S₀ Y₀ (rate t d y))
    (A₃:=joint b c S₀ Y₀ (rate t d y))
    (X₁:=C₀ (rate t d y) 1) (A:=P y) (F₀:=reset (rate t d y) (S₁ y))
    (V₀':=reset (rate t d y) (V y)) (A₄:=reset (rate t d y) (A₀ y))
    (I:=initial d b t P S₁ V A₀ y) (H₁:=A₁ p (rate t d y)) (H₂:=A₂ (rate t d y))
    o.turn u₀.energy (o.eq u₀.energy) rfl (m.idealEq w v) pos (z _ (le_of_lt j))
    t₁ u₀.sum t₃ (by unfold reset;rw [show 1+rate t d y*V y-1=rate t d y*V y by grind];exact t₄)
    t₂ (read p (2*n) y)
  refine ⟨convertMargin j pos e (k y v).2.1 _ (k y v).2.2,?_⟩
  intro step
  obtain ⟨_,_,s₁,s₂,w₀⟩:=pathEst path u₀.bp (le_of_lt j)
  have c₁:= (ordered rev s₁ s₂ u₀.aBounds.1 (le_of_lt u₀.gp)).1
  have c₂ : 1≤joint b c S₀ Y₀ (rate t d y):=by grind (ematch := 0)
  have l₁:=Depth.factorBound step o.range c₁ c₂ (o.eq u₀.energy)
  exact Depth.modulus j (lt_of_lt_of_le zero_lt_one u₀.base) u₀.growth.tp m.pos l₁ e
    (Contact.sign twice y).1 (k y v).1

end

#print axioms Setup.plateauDepth

end Optical.Taper.Fixed

