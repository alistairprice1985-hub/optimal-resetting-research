import SharpFactor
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

variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.sharpPlateau (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n)
    (small : SmallMap (band d₀ n) δ n (t*α) e
      (adjustment rev b c a g d t n C₀ S₀ Y₀ A₁ A₂)) :
    ∃ p, Deck (2*n) (64*(t*α)) p ∧ ∀ M₀,
      Receipt rev b c a g B C₀ S₀ Y₀ (A₁ p) A₂ M₀ →
      ∀ y, band d₀ n y →
        Floor (b*a*g) B M₀ (rate t d y) (∃ i,i<n ∧ y=τ i) ∧
        (patch y → B*t*chain τ n y≤768*((b*a*g)*M₀ (rate t d y)-B) ∧
          (b*a*g)*M₀ (rate t d y)-B≤8*B*t*(13+32*(n:R))*chain τ n y) := by
  have w:=u₀.shrink nodes.left nodes.small
  obtain ⟨p,r,k⟩:=m.contactCancel w hc u₀.growth.dim (u₀.nodes nodes) twice small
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
    o.turn u₀.energy (o.eq u₀.energy) rfl (m.idealEq w v) pos (z.clock _ (le_of_lt j))
    t₁ u₀.sum t₃ (by unfold reset;rw [show 1+rate t d y*V y-1=rate t d y*V y by grind];exact t₄)
    t₂ (read p (2*n) y)
  refine ⟨convertMargin j pos e (k y v).2.1 _ (k y v).2.2.1,?_⟩
  intro hy
  obtain ⟨_,_,h₁,h₂,h₃⟩:=pathEst path u₀.bp (le_of_lt j)
  have l:=(ordered rev h₁ h₂ u₀.aBounds.1 (le_of_lt u₀.gp)).1
  have full:1≤active rev b c a C₀ S₀ Y₀ (rate t d y):=l
  have j₁:1≤joint b c S₀ Y₀ (rate t d y):=by grind (ematch := 0)
  have pb:=lt_of_lt_of_le zero_lt_one u₀.base
  have v₁:=Depth.factorBound hy o.range full j₁ (o.eq u₀.energy)
  refine ⟨Depth.modulus j pb u₀.growth.tp m.pos v₁ e (Contact.sign twice y).1 (k y v).1,?_⟩
  have cap:=w.cap
  have v₂:=factorCap hy o.range u₀.aBounds.2 u₀.aBounds.1
    (show reset (rate t d y) (S₁ y)≤2 by
      have :=(w.rateBound.mul m.middle).bound v
      unfold reset;grind)
    (show reset (rate t d y) (A₀ y)≤2 by
      have :=(w.rateBound.mul m.cross.slope).bound v
      unfold reset;grind)
    (o.eq u₀.energy) t₁ t₃
  exact Depth.upperMargin j pb u₀.growth.tp m.cross.cap v₂ e (Contact.sign twice y).1
    (k y v).2.1 ((k y v).2.2.2 hy)


#print axioms Setup.sharpPlateau

end Optical.Taper.Fixed
