import OpticGain
import OpticAttenuate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem gainReal (x : u.im=0) : (gain u).im=0 := by
  simp only [gain,Pole.quot,subIm,addIm,realIm,x];grind
theorem gainR (x : u.im=0) (p : mag u<1) :
    (gain u).re*(1+u.re)=1-u.re := by
  have j : 0<mag (real 1+u) := by
    have := floorAdd (real 1) u
    rw [magReal zero_le_one] at this;grind
  have e := congrArg C.re (Pole.times j (real 1-u))
  simp only [mulRe,addRe,subRe,addIm,realRe,realIm,x] at e
  unfold gain;grind

theorem gainMono (x : u.im=0) (y : v.im=0) (p : mag u<1) (q : mag v<1)
    (e : u.re≤v.re) : (gain v).re≤(gain u).re := by
  have a : 0<1+u.re := by have := (coordinates u).1.1;grind
  have b : 0<1+v.re := by have := (coordinates v).1.1;grind
  apply (mul_le_mul_iff_of_pos_right (mul_pos a b)).mp
  rw [show (gain v).re*((1+u.re)*(1+v.re))=(gain v).re*(1+v.re)*(1+u.re) by grind,
    show (gain u).re*((1+u.re)*(1+v.re))=(gain u).re*(1+u.re)*(1+v.re) by grind,
    gainR x p,gainR y q]
  grind

namespace Stage.Good
variable {f : Stage R}
theorem tinyR (p : f.Good n) (x : mag u≤1) : 512*mag (f.reflect n u)≤1 := by
  have := p.smallR x;have := p.small;grind
theorem near (p : f.Good n) (x : mag u≤1) :
    1≤2*(gain (f.reflect n u)).re ∧ (gain (f.reflect n u)).re≤3*(2:R)⁻¹ := by
  have i := p.tinyR x
  have a := gainNear (z:=f.reflect n u) (by grind)
  have b := (coordinates (gain (f.reflect n u)-real 1)).1
  rw [subRe,realRe] at b
  have := Field.mul_inv_cancel (a:=(2:R)) (by grind)
  grind

theorem idealEnd (p : f.Good n) (e : Delay x y (L-1)) :
    L*(gain (f.reflect n (real x))).re-(gain (f.reflect n (real y))).re≤2*(L-1) := by
  have j : mag (real x)≤1 := by rw [magReal e.xp];exact le_trans e.order e.yp
  have k : mag (real y)≤1 := by rw [magReal (le_trans e.xp e.order)];exact e.yp
  have i := p.tinyR j
  have m := p.tinyR k
  have h := gainStep (u:=f.reflect n (real x)) (v:=f.reflect n (real y)) (by grind) (by grind)
  have a := p.oscillation e
  have b := (coordinates (gain (f.reflect n (real x))-gain (f.reflect n (real y)))).1.2
  rw [subRe] at b
  have c := mul_le_mul_of_nonneg_right p.small e.hp
  have l := (p.near j).2
  have q := mul_le_mul_of_nonneg_right l e.hp
  have hh : (2:R)*(2:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have q2 := congrArg (fun v => v*(L-1)) hh
  dsimp only at q2
  have := e.hp
  grind
end Stage.Good
#print axioms Stage.Good.idealEnd
end Optical
