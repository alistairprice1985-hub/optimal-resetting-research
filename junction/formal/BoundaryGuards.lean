import TaperGuards
import BoundaryLower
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

theorem guards (j : 0<c) (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1)
    (bnd : x≤L) (F₁ : Shell G₀ 1 X B K b mode) (F₂ : Shell G₀ c⁻¹ Y B K b mode)
    (q : Deck (2*n) (64*(t*α)) p) :
    (x-1)*(1+(1+y)*read p (2*n) y)-ε*(x-1)≤F₁.Y p r ∧
    x-1-ε*(x-1)≤c*F₂.Y (fun _ => 0) r := by
  have j₁ : r*B=x^2-1:=by grind
  have i:=le_of_lt o.range
  have m:=F₁.lower q hr i bnd j₁ o.project
  have a:=F₂.lower (Deck.null (by have :=G₀.zp;grind)) hr i bnd j₁ o.project
  rw [zeroMask] at a
  have v:=mul_le_mul_of_nonneg_left a (le_of_lt j)
  have w:=Field.mul_inv_cancel (show c≠0 by grind)
  have k:=congrArg (fun t => t*(x-1-ε*(x-1))) w
  dsimp only at k;grind

theorem guardOuter (j : 0<c) (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1)
    (bnd : x≤L) (F₁ : Shell G₀ 1 X B K b mode) (F₂ : Shell G₀ c⁻¹ Y B K b mode)
    (q : Deck (2*n) (64*(t*α)) p) (g : Growth n H s D d t h B)
    (i : 0<α) (u : α≤2) (v : ε≤t) :
    (x-1)*(1-charge t n)≤F₁.Y p r ∧
    (x-1)*(1-charge t n)≤c*F₂.Y (fun _ => 0) r := by
  obtain ⟨k,w⟩:=guards j o hr eq bnd F₁ F₂ q
  have m:=(readBound g i u q o.l o.r).1
  have a:=g.spend.1
  have z : 0≤x-1:=by have :=o.range;grind
  have :=mul_le_mul_of_nonneg_left (show 1-charge t n≤1+(1+y)*read p (2*n) y-ε by
    unfold charge;grind) z
  have :=mul_le_mul_of_nonneg_left (show 1-charge t n≤1-ε by
    have :=g.tp;unfold charge;grind) z
  grind

#print axioms guardOuter

end Optical.Taper.Boundary
