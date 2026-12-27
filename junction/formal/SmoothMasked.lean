import SmoothReserve
import SmoothAccuracy
import SmoothCoat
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

open Short.Vol Short.RI
variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

open Lens DiskProof
theorem pay (_i : 0<ε) (j : ε*2^(120*n)≤1) : tolerance n+ε≤reserve (R:=R) n := by
  have h : 0<(2:R)^(120*n):=by
    have :=High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le (120*n))
    rw [Semiring.pow_zero] at this;grind
  have u:=mul_le_mul_of_nonneg_right j (le_of_lt (inv_pos_iff.mpr h))
  rw [Semiring.mul_assoc,Field.mul_inv_cancel (show (2:R)^(120*n)≠0 by grind)] at u
  unfold tolerance reserve;grind

theorem Coat.masked (F : Coat G₀ D X B K) (q : Deck (2*n) (64*z) p)
    (o : 0≤c) (x : c≤1) (y : c*D=1) (l : 2≤d*L)
    (v : ε*2^(120*n)≤1) (t : 120*(n:R)*d≤s)
    (db : 32*d≤1) (bs : 80≤B*d^2) :
    Accuracy B d X c (reserve n) (F.speed p) (mask d p) (2*n+1) := by
  have a:=Lens.masked G₀.setup q G₀.zp G₀.d1 o x y l F.bp G₀.kp (F.base.installed p q)
    (le_of_lt G₀.ep) v (enoughCells G₀ t)
  have i:=smoothAccuracy (F.base.installed p q).arm (F.seg p q) G₀.setup.dp db
    (show 0<B by have :=F.bp;grind) bs F.bound (F.close p q) o x a
  intro u z h P Q j l m
  exact le_trans (i _ _ h _ _ j l m) (mul_le_mul_of_nonneg_right (pay G₀.ep v) (magNN z))
#print axioms Coat.masked

end Optical.Taper
