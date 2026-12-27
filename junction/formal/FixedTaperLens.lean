import FixedTaperCover
import FixedLens

/-! Pass the physical holomorphic finite-arm error through the existing
divided-difference estimate. The optical loss depends on the number of
cells. No positive lower bound on the short physical scale is assumed. -/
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

variable {ε₀ : R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable (F₁ : EndArm G₀ κ₁ X B K e₀ mode) (F₂ : EndArm G₀ κ₂ Y B K e₀ mode)
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.patchBook (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (w : ∀ x,Inside 1 x → J₀.w x≤1)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (f : Supply n s₀ d₀ t α ε₀ e) (cut : 8*δ≤1) (r : Deck (2*n) (64*(t*α)) p) :
    Book patch δ (n+1) (adjustment rev b c a g d t n C₀ S₀ Y₀ F₁.Y
      (F₂.Y (fun _ => 0)) p) e := by
  obtain ⟨F,q,j⟩:=Lens.fixedDisk hc u₀.bp path w id F₁ F₂ rev
    (le_trans zero_le_one u₀.aBounds.1) u₀.aBounds.2 (le_of_lt u₀.gp)
    (le_trans u₀.unit (by grind)) u₀.tiny u₀.base u₀.height r
  have k := GrowthPower.two (R:=R) (100*n)
  have l := Field.inv_mul_cancel (show (2:R)^(100*n)≠0 by grind)
  have z := Correction.estimate (F:=F) (n:=n+1) hc cut (fun z vz => (q z vz).1 _)
    (fun z vz => (mul_le_mul_iff_of_pos_right k).mp
      (by rw [l];exact (q z vz).2))
    (f.disk (((2:R)^(100*n))⁻¹) (by rw [l];exact le_refl _))
  apply z.congr
  intro y hy
  have o:=insideAxis u₀.dp (u₀.bandIn (u₀.growth.patch hy))
  have rate₀:=le_of_lt (o.positive u₀.energy (lt_of_lt_of_le zero_lt_one u₀.base))
  have v:=j y _ _ hy o.split (o.eq u₀.energy) rate₀
  obtain ⟨i,l,k⟩:=tableEq u₀.bp path.last rate₀ id
  rw [v,realRe,i,l,k]
  rfl

include F₁ in
theorem Setup.continuous (C S Y : R → R → R) (c : R) (G : R → R) :
    Pointwise (2*n) (Deck (2*n) (64*(t*α))) patch
      (adjustment rev b c a g d t n C S Y F₁.Y G) := by
  intro y r
  have o:=insideAxis u₀.dp (u₀.bandIn (u₀.growth.patch r))
  exact continuousError (F₁.scalar _ (le_of_lt (o.positive u₀.energy
    (lt_of_lt_of_le zero_lt_one u₀.base)))) _ _ _ _ _ _

#print axioms Setup.patchBook
end Optical.Taper.Fixed
