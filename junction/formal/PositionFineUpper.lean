import PositionFineArms
import PositionFineWeights

/-! Pointwise control on the positive part of the interpolation band. -/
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

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

variable {G : Join.Grid E₀ n (t*α) d s L ε}
variable (o : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include o

theorem forwardAxis (u : band d₀ n y) (j : 0≤y) :
    1≤axis d y*d ∧ 2≤axis d y ∧ axis d y≤L := by
  have a:=insideAxis o.dp (o.bandIn u)
  have i:=a.range
  have m:=a.project
  have k:=a.bandIff.mp (o.bandIn u)
  have :=mul_nonneg (le_of_lt (mul_pos (show 0<axis d y by grind) o.dp)) j
  have :=mul_le_mul_of_nonneg_left o.tiny (show 0≤axis d y by grind)
  exact ⟨by grind,by grind,(mul_le_mul_iff_of_pos_left o.dp).mp
    (by have :=o.cutoff;grind)⟩

theorem adjustUpper (F₁ : EndArm G κ₁ X B K e₀ mode)
    (F₂ : EndArm G κ₂ Y B K e₀ mode) (j₁ : Forward F₁) (j₂ : Forward F₂)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (w : Window (band d₀ n) δ n D d t h)
    (f : Supply n s₀ d₀ t α ε₀ e)
    (hp : Deck (2*n) (64*(t*α)) p)
    (z₀ : Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y p) (F₂.Y (fun _ => 0)) M₀)
    (u : band d₀ n y) (j : 0≤y) :
    adjustment rev b c a g d t n C₀ S₀ Y₀ F₁.Y (F₂.Y (fun _ => 0)) p y ≤ e := by
  have r:=w.nn u
  have k:=insideAxis o.dp (o.bandIn u)
  have eq:=k.eq o.energy
  obtain ⟨_,_,s₁,v₁,a₁⟩:=pathEst path o.bp r
  obtain ⟨h₁,h₂,_⟩:=ordered rev s₁ v₁ o.aBounds.1 (le_of_lt o.gp)
  obtain ⟨i,t₁,l⟩:=forwardAxis o u j
  have y₀:=j₁ _ hp _ _ _ (le_of_lt k.range) i l r eq k.project
  have y₁:=j₂ _ (Deck.null (by have :=G.zp;grind)) _ _ _ (le_of_lt k.range) i l r eq k.project
  rw [zeroMask] at y₁
  have pa:0<α:=by have :=m.pos;grind
  have re:=(readBound o.growth pa m.cross.cap hp u.1 u.2.1).2
  have sp:=o.growth.spend.2
  unfold charge at sp
  have l₀:=mul_le_mul_of_nonneg_left
    (show 1+(1+y)*Taper.read p (2*n) y≤2 by grind (ematch := 0))
    (show 0≤axis d y-1 by have :=k.range;grind)
  obtain ⟨hi,lo⟩:=pay G.hn f
  have q₀ : 1≤joint b c S₀ Y₀ (rate t d y) := by grind (ematch := 0)
  unfold adjustment
  exact le_trans (twoArms (b:=(axis d y-1)*(1+(1+y)*Taper.read p (2*n) y))
    t₁ j (le_of_lt (precisePos n)) lo (z₀.left _ r) q₀ h₁ h₂ (tab y u).1
    (by grind (ematch := 0)) y₀ (by grind (ematch := 0))) hi

#print axioms adjustUpper

end Precise
end Optical.Taper.Fixed

