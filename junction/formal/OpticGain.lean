import OpticFraction
import OpticDelay
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem reciprocalDiff {A D E F : C R} (i : u*D=A) (j : v*E=F)
    (d : 1≤mag D) (l : mag v≤1) :
    mag (u-v)≤mag (A-F)+mag (D-E) := by
  have m := mul_le_mul_of_nonneg_left d (magNN (u-v))
  rw [Semiring.mul_one,←magMul] at m
  have q := cprod l (le_refl (mag (D-E)))
  rw [Semiring.one_mul] at q
  apply le_trans m
  rw [←i,←j,show (u-v)*D=(u*D-v*E)-v*(D-E) by apply Bridge.ext <;> simp <;> grind]
  exact le_trans (magSub _ _) (by grind)

namespace Stage.Good
variable {f : Stage R}
theorem oscillation (p : f.Good n) (e : Delay x y h) :
    mag (f.reflect n (real y)-f.reflect n (real x))≤f.budget n*h := by
  have j : mag (real x)≤1 := by rw [magReal e.xp];exact le_trans e.order e.yp
  have k : mag (real y)≤1 := by rw [magReal (le_trans e.xp e.order)];exact e.yp
  have l : mag (f.reflect n (real x))≤1 := by
    have := p.smallR j;have := p.small;grind
  apply le_trans (reciprocalDiff (p.eq k) (p.eq j) (p.dSize k) l)
  have b := e.step (size f.Q (n+1) k) (e.poly f.Q (n+1))
  have a := e.poly f.P (n+1)
  rw [D,D,show ∀ u v z:C R,u+v-(u+z)=v-z by intros;apply Bridge.ext <;> simp <;> grind,A,A,budget]
  grind
end Stage.Good

def gain (z : C R) := Pole.quot (real 1-z) (real 1+z)
theorem denominator (x : 2*mag z≤1) : 1≤2*mag (real 1+z) := by
  have i := floorAdd (real 1) z
  rw [magReal zero_le_one] at i
  grind
theorem gainEq (x : 2*mag z≤1) : gain z*(real 1+z)=real 1-z :=
  Pole.times (by have := denominator x;grind) _
theorem gainStep (a : 2*mag u≤1) (b : 2*mag v≤1) :
    mag (gain u-gain v)≤8*mag (v-u) := by
  have k := mulWeak zero_le_one zero_le_one (denominator a) (denominator b)
  have i := mul_le_mul_of_nonneg_left k (magNN (gain u-gain v))
  have e : (gain u-gain v)*((real 1+u)*(real 1+v))=real 2*(v-u) := by
    rw [show (gain u-gain v)*((real 1+u)*(real 1+v))=
      gain u*(real 1+u)*(real 1+v)-gain v*(real 1+v)*(real 1+u) by apply Bridge.ext <;> simp <;> grind,
      gainEq a,gainEq b]
    apply Bridge.ext <;> simp <;> grind
  have t := congrArg mag e
  rw [magMul,magMul,magMul,magReal (by grind)] at t
  grind
theorem gainNear (p : 2*mag z≤1) : mag (gain z-real 1)≤8*mag z := by
  have y : 2*mag (real (0:R))≤1 := by rw [magReal (le_refl _)];grind
  have h : gain (real (0:R))=real 1 := by
    apply Pole.cancel (q:=real 1+real 0) (by have := denominator y;grind)
    rw [gainEq y]
    apply Bridge.ext <;> simp <;> grind
  have k := gainStep p y
  rw [h,Pole.magNeg] at k
  exact k
#print axioms Stage.Good.oscillation
#print axioms gainNear
end Optical
