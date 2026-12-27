import BridgeSeriesOps
import OpticPoly
import SwitchBMAdd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
structure Delay (x y h : R) : Prop where
  xp : 0≤x
  order : x≤y
  yp : y≤1
  hp : 0≤h
  gap : y-x≤(1-y)*h
namespace Delay
variable {E : R → R}
theorem exp (e : Switch.BM.Exponential E) (p : 0≤s) (q : 1≤L) :
    Delay (E (-s*L)) (E (-s)) (L-1) := by
  have j : E (-s)*E s=1 := by rw [←e.add,show -s+s=0 by grind,e.zero]
  have m : E (-s*L)=E (-s)*E (-s*(L-1)) := by rw [←e.add];congr 1;grind
  have u (t : R) (tp : 0≤t) : E (-t)≤1 := by
    have a := mul_le_mul_of_nonneg_left (e.lower t) (le_of_lt (e.pos (-t)))
    rw [←e.add,show -t+t=0 by grind,e.zero] at a
    have := mul_nonneg (le_of_lt (e.pos (-t))) tp
    grind
  have r : 0≤L-1 := by grind
  have v : E (-s*(L-1))≤1 := by rw [show -s*(L-1)= -(s*(L-1)) by grind];exact u _ (mul_nonneg p r)
  refine ⟨le_of_lt (e.pos _),?_,u _ p,r,?_⟩
  · rw [m]
    have := mul_le_mul_of_nonneg_left v (le_of_lt (e.pos (-s)))
    grind
  have a := mul_le_mul_of_nonneg_left (e.lower s) (le_of_lt (e.pos (-s)))
  have b := mul_le_mul_of_nonneg_left (e.lower (-s*(L-1))) (le_of_lt (e.pos (-s)))
  rw [j] at a
  have := mul_le_mul_of_nonneg_right a r
  grind

theorem step (e : Delay x y h) (a : mag u≤b) (v' : mag (u-v)≤b*h) :
    mag (real y*u-real x*v)≤b*h := by
  have i : mag (real (y-x)*u)≤(y-x)*b := cprod (by rw [magReal (by have := e.order;grind)];exact le_refl _) a
  have j : mag (real x*(u-v))≤x*(b*h) := cprod (by rw [magReal e.xp];exact le_refl _) v'
  rw [show real y*u-real x*v=real (y-x)*u+real x*(u-v) by apply Bridge.ext <;> simp <;> grind]
  have q := le_trans (magNN _) a
  have := mul_le_mul_of_nonneg_right e.gap q
  have := mul_le_mul_of_nonneg_right e.order (mul_nonneg q e.hp)
  exact le_trans (cnorm i j) (by grind)

theorem poly (e : Delay x y h) (p : Nat → R) (n : Nat) :
    mag (valP p n (real y)-valP p n (real x))≤cost p n*h := by
  induction n generalizing p with
  | zero => rw [valP,valP,magIdent,cost];grind
  | succ n ih =>
    have t := e.step (size (drop p) n (z:=real y)
      (by rw [magReal (le_trans e.xp e.order)];exact e.yp)) (ih (drop p))
    rw [valP,valP,show ∀ a b c:C R,a+b-(a+c)=b-c by intros;apply Bridge.ext <;> simp <;> grind,cost]
    have := mul_nonneg (normNN (p 0)) e.hp
    grind
end Delay
#print axioms Delay.exp
end Optical
