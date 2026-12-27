import FineChange
import FineForward
import TaperClose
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

theorem adjustedUpper (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (w : Window (band d n) δ n D d t h)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Boundary.Shell G₀ 1 X B K b mode) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode)
    (q : Deck (2*n) (64*(t*α)) p)
    (z : Measured b c B C₀ S₀ Y₀ (F₁.Y p) (fun r => c*F₂.Y (fun _ => 0) r) M₀)
    (u : band d n y) (j₁ : 0≤y) :
    adjust b c d t n C₀ S₀ Y₀ F₁.Y (fun r => c*F₂.Y (fun _ => 0) r) p y≤e := by
  have o:=insideAxis g.dp u
  have eq:=o.eq g.energy
  have r:=w.nn u
  obtain ⟨_,_,s₁,v₁,a₁⟩:=pathEst path m.bp r
  obtain ⟨j,t₁,x⟩:=forward g u j₁ v
  have k:=scaledResponse path.last (by have :=path.length;have :=m.bp;grind) o r eq g.bp x j f F₂
  have y₀:=response F₁ q r g.bp (le_of_lt o.range) x eq o.project f j
  have p₀ : 0<α:=by have :=m.pos;grind
  have read₀:=(readBound g p₀ m.cross.cap q u.1 u.2.1).2
  have s:=g.spend.2
  unfold charge at s
  have j₀:=mul_le_mul_of_nonneg_left
    (show 1+(1+y)*read p (2*n) y≤2 by grind (ematch := 0))
    (show 0≤axis d y-1 by grind)
  have :=mul_le_mul_of_nonneg_right (le_of_lt o.range) (le_of_lt f.eps)
  obtain ⟨hi,lo⟩:=powerPrice f G₀.hn
  unfold adjust
  exact le_trans (twoArms (a:=joint b c S₀ Y₀ (rate t d y))
    (b:=(axis d y-1)*(1+(1+y)*read p (2*n) y)) t₁ j₁ (le_of_lt f.eps) lo (z.left _ r) (by grind (ematch := 0))
    s₁ v₁ (middleBound m w a u) (by grind (ematch := 0)) (by grind (ematch := 0)) k) hi
#print axioms adjustedUpper
end Fine

end Optical.Taper
