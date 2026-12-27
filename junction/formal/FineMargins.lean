import BoundaryClose
import FineHeight
import FineAbove
import TaperMiddle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

variable {mode : Boundary.Design R}
open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}

structure Margins (τ θ : Nat → R) (n k : Nat) (d t b B σ : R) (M : R → R) : Prop where
  high : ∀ y,band d n y → Clear τ k σ θ y → B<b*M (rate t d y) ∧
    (0≤y → (1+σ^12)*B≤b*M (rate t d y))
  low : ∀ i,i<k → θ i=1 → b*M (rate t d (τ i))<B

theorem margins
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (w : Window (band d n) δ n D d t h)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Boundary.Shell G₀ 1 X B K b mode) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode)
    (u : Budget n k σ) (nodes : Centres n k σ τ) (h₀ : Rows τ k n F₀)
    (base₀ : Base (band d n) n (t*α) (ideal d b t P s₀ V A₀) p)
    (b₁ : Box k θ)
    (z : Measured b c B C₀ S₀ Y₀ (F₁.Y (shift p (t*α) σ F₀ k θ))
      (fun r => c*F₂.Y (fun _ => 0) r) M₀) : Margins τ θ n k d t b B σ M₀ := by
  have pos:=mul_pos g.tp (show 0<α by have :=m.pos;grind)
  have q:=h₀.shifted u b₁ base₀.good pos
  have l:=u.error pos f.small
  have s (y) (r : band d n y) := marginEq (A₁:=F₁.Y)
    (p:=shift p (t*α) σ F₀ k θ) path m w a g.energy g.bp z r
  constructor
  · intro y hy cy
    have o:=insideAxis g.dp hy
    have i:=o.positive g.energy g.bp
    have j:=scaleAt path m.bp g.dp g.bp g.energy hy
    have adj:=Boundary.adjustedLower path m a w g f v F₁ F₂ q hy
    have r₀:=rise u nodes h₀ base₀ pos b₁ (normOf (le_of_lt hy.1) (le_of_lt hy.2.1))
      hy cy (le_trans (by grind) adj)
    have s₀:=s y hy
    dsimp only [margin] at s₀
    constructor
    · have :=mul_pos j (lt_of_lt_of_le (mul_pos pos (power_pos u.pos 9)) r₀)
      apply (mul_lt_mul_iff_of_pos_left i).mp
      grind (ematch := 0)
    intro r
    obtain ⟨_,_,s₁,_,a₁⟩:=pathEst path m.bp (le_of_lt i)
    exact u.height g i m.pos (weight r o.range s₁
      (show 1≤joint b c S₀ Y₀ (rate t d y) by grind) (o.eq g.energy)) s₀ r₀
  intro i hi off
  have a₀:=nodes.arc i hi
  have :=u.pos
  have hy:=a₀.window u g.tiny (by grind : τ i-σ≤τ i) (by grind)
  have adj:=adjustedUpper path m a w g f v F₁ F₂ q z hy a₀.lo
  have h₁:=fall u nodes h₀ base₀ pos b₁ hi hy off (le_trans adj l)
  have r:=(insideAxis g.dp hy).positive g.energy g.bp
  have j:=scaleAt path m.bp g.dp g.bp g.energy hy
  have s₀:=s _ hy
  dsimp only [margin] at s₀
  have :=mul_lt_mul_of_pos_left h₁ j
  apply (mul_lt_mul_iff_of_pos_left r).mp
  grind (ematch := 0)
#print axioms margins

end Fine

end Optical.Taper
