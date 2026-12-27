import ContactCancel
import ContactScale
import ContactWeights
import SmoothMiddle
import DepthScale
import BoundaryClose
import TaperMiddle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Boundary
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open PolynomialArms (Deep)

def Sharp (b B d t : R) (n : Nat) (τ : Nat → R) (M : R → R) :=
  ∀ y,band d n y → patch y → B*t*chain τ n y≤768*(b*M (rate t d y)-B) ∧
    b*M (rate t d y)-B≤8*B*t*(13+32*(n:R))*chain τ n y

theorem realizeSharp (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (u : ∀ x,Inside 1 x → J₀.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Shell G₀ 1 X B K b mode) (F₂ : Shell G₀ c⁻¹ Y B K b mode)
    (l : Nodes (band d n) δ τ n) (j : Contact.Pairs τ n) :
    ∃ p, Deck (2*n) (64*(t*α)) p ∧ ∀ M,Measured b c B C₀ S₀ Y₀ (F₁.Y p)
      (fun r => c*F₂.Y (fun _ => 0) r) M →
      Plateau b B d t n τ M ∧ Sharp b B d t n τ M := by
  have w:=g.window l.left l.small
  have sm:=adjustSmall hc path u m₀ m a g f v F₁ F₂ l
  obtain ⟨p,qp,r⟩:=m.contactCancel w hc g.dim l j sm
  refine ⟨p,qp,?_⟩
  intro M z
  constructor
  · intro y hy
    have e:=marginEq (A₁:=F₁.Y) (p:=p) path m w a g.energy g.bp z hy
    have k:=(insideAxis g.dp hy).positive g.energy g.bp
    have v₀:=scaleAt path m.bp g.dp g.bp g.energy hy
    exact convertMargin k v₀ e (r y hy).2.1 _ (r y hy).2.2.1
  intro y hy step
  have e:=marginEq (A₁:=F₁.Y) (p:=p) path m w a g.energy g.bp z hy
  have o:=insideAxis g.dp hy
  have k:=o.positive g.energy g.bp
  obtain ⟨_,_,c₁,_,c₂⟩:=pathEst path m.bp (le_of_lt k)
  have l₁:=Depth.factorBound step o.range c₁
    (show 1≤joint b c S₀ Y₀ (rate t d y) by grind) (o.eq g.energy)
  refine ⟨Depth.modulus k g.bp g.tp m.pos l₁ e (Contact.sign j y).1 (r y hy).1,?_⟩
  exact Depth.upperMargin k g.bp g.tp m.cross.cap
    (Depth.fromAlignment m w a g.dp hy step g.energy) e (Contact.sign j y).1
    (r y hy).2.1 ((r y hy).2.2.2 step)

#print axioms realizeSharp

end Optical.Taper.Boundary

