import DepthScale
import TaperBand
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

variable {qs : List R} {P s₀ V A₀ : R → R} {φ : (Nat → R) → R → R}

namespace Depth

theorem upperBottom (l : patch y) (m : 1<x) (b : s≤2) (c : a≤2)
    (j : B*r=x^2-1) : bottom y x s a ≤ 4*B*r := by
  have i : 0≤x-1:=by grind
  have :=mul_le_mul_of_nonneg_left c i
  have u : base x s a≤2*x:=by unfold base;grind
  unfold patch at l
  have :=normSides y
  have :=mul_le_mul_of_nonneg_right u (show 0≤1+y by grind)
  have :=mul_le_mul_of_nonneg_left (show 1+y≤2 by grind) (show 0≤2*x by grind)
  have :=mul_le_mul_of_nonneg_left (show base x s a*(1+y)≤4*(x+1) by grind) i
  unfold bottom;grind (ematch := 0)

theorem upperMargin (i : 0<r) (b₀ : 0<B) (p : 0<t) (g : α≤2)
    (b₁ : a≤4*B*r) (b₂ : r*(b*M-B)=a*x) (v : 0≤y) (ox : 0≤x)
    (u : x≤y*(t*α*(13+32*(n:R)))) :
    b*M-B≤8*B*t*(13+32*(n:R))*y := by
  have k:=cast_nn (R:=R) n
  have j:=mul_le_mul_of_nonneg_left g (mul_nonneg (mul_nonneg v (le_of_lt p))
    (show 0≤13+32*(n:R) by grind))
  have q : x≤2*t*(13+32*(n:R))*y:=by grind (ematch := 0)
  have z:=mul_le_mul_of_nonneg_right b₁ ox
  have e:=mul_le_mul_of_nonneg_left q (show 0≤4*B*r by have:=mul_pos b₀ i;grind)
  apply (mul_le_mul_iff_of_pos_left i).mp
  grind (ematch := 0)

variable {C₀ S₀ Y₀ : R → R → R}

theorem fromAlignment (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (w : Window (band d n) δ n D d t h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (dp : 0<d) (u : band d n y) (p : patch y) (en : B*t*d^2=1) :
    bottom y (axis d y) (S₀ (rate t d y) 1) (joint b c S₀ Y₀ (rate t d y)) ≤ 4*B*rate t d y := by
  have o:=insideAxis dp u
  apply upperBottom p o.range _ _ (o.eq en)
  · rw [(a y u).2.1]
    have h₀:=(w.rateBound.mul m.middle).bound u
    have :=w.cap
    unfold reset;grind
  rw [(a y u).2.2.2]
  have h₀:=(w.rateBound.mul m.cross.slope).bound u
  have :=w.cap
  unfold reset;grind
#print axioms fromAlignment
end Depth

end Optical.Taper
