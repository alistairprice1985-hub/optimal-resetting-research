import TaperCorr
import TaperLow
import Growth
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

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

theorem zeroMask (n : Nat) (y : R) : read (fun _ => (0:R)) n y=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readStep]
    change 0+y*read (fun _ => 0) n y=0
    rw [ih];grind

theorem guards (j : 0<c) (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1)
    (bnd : x≤L) (F₁ : Join.Family G₀ 1 X B K) (F₂ : Join.Family G₀ c⁻¹ Y B K)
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

def charge (t : R) (n : Nat) := 2048*t*(n:R)^2

theorem Growth.spend (g : Growth n H s D d t h B) :
    t≤1024*t*(n:R)^2 ∧ 2*charge t n≤1 := by
  have k:=g.price
  have v:=g.n_sq
  have l:=g.big
  have h₀:=mul_le_mul_of_nonneg_left (show 1≤(n:R)^2 by grind) (le_of_lt g.tp)
  unfold charge;grind

theorem tiltedRead (j : 0<z) (q : Deck (2*n) (64*z) p)
    (o : -1<y) (u : y<1) :
    -(512*z*(n:R)^2)≤(1+y)*read p (2*n) y ∧ (1+y)*read p (2*n) y≤512*z*(n:R)^2 := by
  have k:=q.readMax (show 0≤64*z by grind) (normOf (x:=y) (b:=1) (by grind) (by grind))
  rw [Semiring.natCast_mul,show ((2:Nat):R)=2 by grind] at k
  have k₀:=mul_le_mul_of_nonneg_left k (show 0≤1+y by grind)
  have k₁:=mul_le_mul_of_nonneg_right (show 1+y≤2 by grind)
    (mul_nonneg (sq_nonneg (a:=(2:R)*(n:R))) (show 0≤64*z by grind))
  obtain ⟨l,r⟩:=normSides (read p (2*n) y)
  have :=mul_le_mul_of_nonneg_left l (show 0≤1+y by grind)
  have :=mul_le_mul_of_nonneg_left r (show 0≤1+y by grind)
  grind


theorem readBound (g : Growth n H s D d t h B) (i : 0<α) (j : α≤2)
    (q : Deck (2*n) (64*(t*α)) p) (o : -1<y) (u : y<1) :
    -(1024*t*(n:R)^2)≤(1+y)*read p (2*n) y ∧
    (1+y)*read p (2*n) y≤1024*t*(n:R)^2 := by
  have h₀:=tiltedRead (mul_pos g.tp i) q o u
  have :=mul_le_mul_of_nonneg_left j (mul_nonneg (le_of_lt g.tp) (sq_nonneg (a:=(n:R))))
  grind

theorem guardOuter (j : 0<c) (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1)
    (bnd : x≤L) (F₁ : Join.Family G₀ 1 X B K) (F₂ : Join.Family G₀ c⁻¹ Y B K)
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

end Optical.Taper
