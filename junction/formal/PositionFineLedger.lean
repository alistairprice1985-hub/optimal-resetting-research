import FixedTaper
import FineMargins

/-! The weighted clock identity and the height lost in passing from
a polynomial margin to the normalized mean. -/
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

structure Signs (τ θ : Nat → R) (n k : Nat) (d₀ d t Z B σ : R) (M : R → R) : Prop where
  high : ∀ y, band d₀ n y → Fine.Clear τ k σ θ y → B<Z*M (rate t d y) ∧
    (0≤y → (1+σ^12)*B≤Z*M (rate t d y))
  low : ∀ i,i<k → θ i=1 → Z*M (rate t d (τ i))<B

theorem height (u : Fine.Budget n k σ) (w : Growth n H s₀ D d₀ t h B₀)
    (bp : 0<B) (l : 0<r) (p : 1≤12*α) (s : B*r≤4*a)
    (j : r*(b*M-B)=a*x) (v : t*α*σ^9≤x) : (1+σ^12)*B≤b*M := by
  have i:=mul_pos w.tp (show 0<α by grind)
  have :=mul_pos i (power_pos u.pos 9)
  have k:=Depth.modulus l bp w.tp p s j (le_of_lt (power_pos u.pos 9)) (by grind)
  have :=mul_le_mul_of_nonneg_left (u.wall w) (le_of_lt bp)
  grind (ematch := 0)

variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem identity (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (w : Window (band d₀ n) δ n D d t h)
    (z : Receipt rev b c a g B C₀ S₀ Y₀ (A₁ p) A₂ M₀)
    (v : band d₀ n y) :
    let r := rate t d y
    r*(b*a*g*M₀ r-B) =
      bottom y (axis d y) (active rev b c a C₀ S₀ Y₀ r) (joint b c S₀ Y₀ r) *
        (ideal d b t P S₁ V A₀ y+
          adjustment rev b c a g d t n C₀ S₀ Y₀ A₁ A₂ p y+
          Taper.read p (2*n) y) := by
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
  exact e

#print axioms identity

end Precise
end Optical.Taper.Fixed

