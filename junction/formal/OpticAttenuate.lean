import OpticPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem charge (a : 0≤s) (b : 0≤t) (h : t+s≤r) (l : 2*t≤1) (p : 0≤x)
    (j : (1-2*s)*x≤y) (k : (1-2*t)*y≤w) :
    (1-2*r)*x≤w := by
  have i := mul_le_mul_of_nonneg_left j (show 0≤1-2*t by grind)
  have m := mul_nonneg a b
  have v := mul_le_mul_of_nonneg_right (show 1-2*r≤(1-2*t)*(1-2*s) by grind) p
  grind

namespace Stage.Good
variable {f : Stage R}
theorem attenuate (p : f.Good n) (l : mag z≤1) (k : Nat) (a : mag u≤1) (b : mag v≤1) :
    (1-2*f.budget n)*mag (f.path k z u-f.path k z v)≤mag z^k*mag (u-v) := by
  induction k generalizing f with
  | zero =>
    rw [path,path,Semiring.pow_zero]
    have := mul_nonneg (f.nn n) (magNN (u-v))
    grind
  | succ k ih =>
    have i := mul_le_mul_of_nonneg_left (ih p.step) (magNN z)
    have j : mag (z*f.next.path k z u)≤1 := by
      have := cprod l (p.step.disk l k a);grind
    have t : mag (z*f.next.path k z v)≤1 := by
      have := cprod l (p.step.disk l k b);grind
    rw [path,path,Semiring.pow_succ]
    apply charge (normNN f.coeff) (f.next.nn n) p.loss (by have := p.step.small;grind)
      (magNN _) (phiLip p.tiny j t)
    rw [show ∀ z a b : C R,z*a-z*b=z*(a-b) by intros;apply Bridge.ext <;> simp <;> grind,magMul]
    grind

theorem error (p : f.Good n) (l : mag z≤1) (k : Nat) (a : mag u≤1) :
    mag (f.path k z u-f.reflect n z)≤4*mag z^k := by
  have i := (p.advanced k).unitR l
  have j := p.attenuate l k a i
  rw [p.recovers l k] at j
  have h := mul_le_mul_of_nonneg_left
    (show mag (u-(f.exit k).reflect n z)≤2 by have := magSub u ((f.exit k).reflect n z);grind)
    (High.pow_nn (magNN z) k)
  have t := mul_le_mul_of_nonneg_right p.small (magNN (f.path k z u-f.reflect n z))
  have := magNN (f.path k z u-f.reflect n z)
  grind

theorem monotone (p : f.Good n) (q : 0≤x) (l : x≤1) (k : Nat) (a : mag u≤1) (b : mag v≤1)
    (r : u.im=0) (s : v.im=0) (e : u.re≤v.re) :
    (f.path k (real x) u).re≤(f.path k (real x) v).re := by
  induction k generalizing f with
  | zero => exact e
  | succ k ih =>
    have y : mag (real x)≤1 := by rw [magReal q];exact l
    rw [path,path]
    apply phiMono p.tiny
    · have := cprod y (p.step.disk y k a);grind
    · have := cprod y (p.step.disk y k b);grind
    · rw [mulIm,realPath _ _ _ r,realIm];grind
    · rw [mulIm,realPath _ _ _ s,realIm];grind
    rw [mulRe,mulRe,realRe,realIm]
    have := mul_le_mul_of_nonneg_left (ih p.step) q
    grind
end Stage.Good
#print axioms Stage.Good.error
#print axioms Stage.Good.monotone
end Optical
