import BoundaryGuards
import BoundaryPatch
import BoundaryCorr
import TaperClose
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

theorem adjustedLower (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (w : Window (band d n) δ n D d t h)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Shell G₀ 1 X B K b mode) (F₂ : Shell G₀ c⁻¹ Y B K b mode)
    (q : Deck (2*n) (64*(t*α)) p) (u : band d n y) :
    -e≤adjust b c d t n C₀ S₀ Y₀ F₁.Y (fun r => c*F₂.Y (fun _ => 0) r) p y := by
  have j:=path.last
  have i:=m.bp
  have o:=insideAxis w.left u
  have eq:=o.eq g.energy
  have k:=(mul_le_mul_iff_of_pos_left g.dp).mp (le_trans (o.bandIff.mp u) v)
  have r:=w.nn u
  obtain ⟨_,_,s₁,v₁,a₁⟩:=pathEst path i r
  obtain ⟨l,r'⟩:=guards j o r eq k F₁ F₂ q
  have p₀ : 0<α := by have :=m.pos;grind
  have h₀:=readBound g p₀ m.cross.cap q u.1 u.2.1
  have a₀:=g.spend
  unfold charge at a₀
  have h₁:=middleBound m w a u
  have j₁:=f.tiny
  have h₂:=mul_le_mul_of_nonneg_left (w.skewCap u).2.2.1 (le_of_lt f.ep)
  unfold plusY at h₂
  have :=f.width
  have :=f.ep
  have :=f.eps
  exact residualBound o.range (by grind (ematch := 0)) (by grind (ematch := 0))
    (by grind (ematch := 0)) (by grind (ematch := 0)) (le_of_lt f.eps)
    (by grind (ematch := 0)) (by grind (ematch := 0)) (by grind (ematch := 0))
    l r' u.1 (by grind (ematch := 0))

theorem adjustSmall (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (u : ∀ x,Inside 1 x → J₀.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Shell G₀ 1 X B K b mode) (F₂ : Shell G₀ c⁻¹ Y B K b mode)
    (l : Nodes (band d n) δ τ n) :
    SmallMap (band d n) δ n (t*α) e
      (adjust b c d t n C₀ S₀ Y₀ F₁.Y (fun r => c*F₂.Y (fun _ => 0) r)) := by
  have v₀ : 2≤d*L:=by have :=g.big;grind
  have w:=g.window l.left l.small
  exact ⟨f.small,continuousAdjust hc g.energy g.bp (fun _ j => g.patch j) F₁ _ _ _ _ _ _,
    fun _ q => patchBook hc m.bp path u m₀ F₁ F₂ g f v₀ (Contact.nodeInner l g.dim) q,
    fun _ q _ hy _ => adjustedLower path m a w g f v F₁ F₂ q hy⟩

#print axioms adjustSmall

end Optical.Taper.Boundary
