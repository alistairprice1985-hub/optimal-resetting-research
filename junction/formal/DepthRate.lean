import Place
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

namespace Depth
variable {qs : List R}

theorem depthCost (p : 0<t) (d : R) (a : patch x) (b : patch y) (j : x≤y) :
    rate t d y-rate t d x≤32*t*(y-x) := by
  unfold patch at *
  have :=normSides x
  have :=normSides y
  have v:=rateId (show 0<lessY x by unfold lessY;grind) t d
  have w:=rateId (show 0<lessY y by unfold lessY;grind) t d
  unfold lessY plusY at v w
  have eq : (1-x)^2*(1-y)^2*(rate t d y-rate t d x)=4*t*(y-x)*(1-x*y):=by
    have :=congrArg (fun r=>(1-y)^2*r) v
    have :=congrArg (fun r=>(1-x)^2*r) w
    grind
  have n :=mul_nonneg (show 0≤x+1/4 by grind) (show 0≤y+1/4 by grind)
  have :=sq_nonneg (a:=x)
  have :=sq_nonneg (a:=y)
  have u : 1≤4*((1-x)^2*(1-y)^2):=by
    have :=mulWeak (show (0:R)≤1 by grind) (show (0:R)≤1 by grind)
      (show 1≤2*(1-x)^2 by grind) (show 1≤2*(1-y)^2 by grind)
    grind
  have e : 0≤t*(y-x):=mul_nonneg (le_of_lt p) (by grind)
  apply (mul_le_mul_iff_of_pos_left (show 0<(1-x)^2*(1-y)^2 by grind)).mp
  rw [eq]
  have :=mul_le_mul_of_nonneg_right u e
  have :=mul_le_mul_of_nonneg_left (show 1-x*y≤2 by grind) e
  grind (ematch := 0)

theorem squarePrice (p : 0<t) (d : R) (a : patch x) (b : patch y) :
    (rate t d y-rate t d x)^2≤(32*t)^2*(y-x)^2 := by
  have aux {x y : R} (u : patch x) (v : patch y) (l : x≤y) :
      (rate t d y-rate t d x)^2≤(32*t)^2*(y-x)^2:=by
    have k:=depthCost p d u v l
    have m : 0≤rate t d y-rate t d x:=by
      by_cases g : x=y
      · rw [g];grind
      unfold patch at *
      have :=normSides x
      have :=normSides y
      have :=rateStrict p d (by grind : -1<x) (by grind : x<y) (by grind)
      grind
    have :=mulWeak m m k k
    grind
  rcases (show x≤y ∨ y≤x from le_total) with l|l
  · exact aux a b l
  have :=aux b a l
  grind
#print axioms squarePrice
end Depth
end Optical.Taper
