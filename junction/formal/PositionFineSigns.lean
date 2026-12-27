import PositionFineLedger
import PositionFineUpper

/-! Sign conditions on the parameter cube and at separated barrier points. -/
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

theorem margins (o : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (F₁ : EndArm G κ₁ X B K e₀ mode) (F₂ : EndArm G κ₂ Y B K e₀ mode)
    (j₁ : Forward F₁) (j₂ : Forward F₂)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (w : Window (band d₀ n) δ n D d t h)
    (f : Supply n s₀ d₀ t α ε₀ e) (fee : 2*ε≤ε₀)
    (u : Fine.Budget n k σ) (nodes : Fine.Centres n k σ τ) (h₀ : Fine.Rows τ k n F₀)
    (base₀ : Fine.Base (band d₀ n) n (t*α) (ideal d b t P S₁ V A₀) p)
    (b₁ : Box k θ)
    (z₀ : Receipt rev b c a g B C₀ S₀ Y₀
      (F₁.Y (Fine.shift p (t*α) σ F₀ k θ)) (F₂.Y (fun _ => 0)) M₀) :
    Signs τ θ n k d₀ d t (b*a*g) B σ M₀ := by
  have pos:=mul_pos o.growth.tp (show 0<α by have :=m.pos;grind)
  have deck:=h₀.shifted u b₁ base₀.good pos
  have l:=u.error pos f.small
  have eq (y) (r : band d₀ n y) := identity o (A₁:=F₁.Y)
    (p:=Fine.shift p (t*α) σ F₀ k θ) path m tab w z₀ r
  have bp:=lt_of_lt_of_le zero_lt_one o.base
  constructor
  · intro y hy cy
    have ax:=insideAxis o.dp (o.bandIn hy)
    have i:=ax.positive o.energy bp
    have j:=o.positive path hy
    have adj:=o.clamp F₁ F₂ path m tab w f fee deck hy
    have r₀:=Fine.rise u nodes h₀ base₀ pos b₁ (normOf (le_of_lt hy.1) (le_of_lt hy.2.1))
      hy cy (le_trans (by grind) adj)
    have s₀:=eq y hy
    constructor
    · have :=mul_pos j (lt_of_lt_of_le (mul_pos pos (power_pos u.pos 9)) r₀)
      apply (mul_lt_mul_iff_of_pos_left i).mp
      grind (ematch := 0)
    intro r
    obtain ⟨_,_,s₁,v₁,_⟩:=pathEst path o.bp (le_of_lt i)
    have h₁:=(ordered rev s₁ v₁ o.aBounds.1 (le_of_lt o.gp)).1
    exact height u o.growth bp i m.pos (Fine.weight r ax.range h₁
      (show 1≤joint b c S₀ Y₀ (rate t d y) by grind) (ax.eq o.energy)) s₀ r₀
  intro i hi off
  have a₀:=nodes.arc i hi
  have :=u.pos
  have hy:=a₀.window u o.growth.tiny (by grind : τ i-σ≤τ i) (by grind)
  have adj:=adjustUpper o F₁ F₂ j₁ j₂ path m tab w f deck z₀ hy a₀.lo
  have h₁:=Fine.fall u nodes h₀ base₀ pos b₁ hi hy off (le_trans adj l)
  have r:=(insideAxis o.dp (o.bandIn hy)).positive o.energy bp
  have j:=o.positive path hy
  have s₀:=eq _ hy
  have :=mul_lt_mul_of_pos_left h₁ j
  apply (mul_lt_mul_iff_of_pos_left r).mp
  grind (ematch := 0)

#print axioms margins

end Precise
end Optical.Taper.Fixed

