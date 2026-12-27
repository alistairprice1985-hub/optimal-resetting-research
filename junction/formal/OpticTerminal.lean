import OpticReal
import OpticLoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem loadReal (a b : R) : (load (real a) (real b)).im=0 := by
  simp only [load,Pole.quot,addIm,subIm,realIm];grind
theorem trueLoad (t : 0<L) (q : 0<l) : mag (load (real L) (real l))<1 :=
  loadDisk (by unfold dot;simp only [realRe,realIm];have := mul_pos t q;grind)
theorem compareLoad (t : 0<L) (q : 0<l) (s : u.im=0) (a : mag u<1)
    (j : L*(gain u).re≤l) : (load (real L) (real l)).re≤u.re := by
  have b : 0<1+u.re := by have := (coordinates u).1.1;grind
  have i := mul_le_mul_of_nonneg_right j (le_of_lt b)
  rw [Semiring.mul_assoc,gainR s a] at i
  have h : 0<mag (real L+real l) := by
    rw [show real L+real l=real (L+l) by apply Bridge.ext <;> simp <;> grind,magReal (by grind)]
    grind
  have e := congrArg C.re (Pole.times h (real L-real l))
  simp only [mulRe,addIm,addRe,subRe,realRe,realIm] at e
  apply (mul_le_mul_iff_of_pos_right (show 0<L+l by grind)).mp
  unfold load
  grind
namespace Stage.Good
variable {f : Stage R}
theorem terminal (p : f.Good n) (e : Delay x y (L-1)) (k : Nat)
    (h : 2*(L-1)≤s) :
    let u := (f.exit k).reflect n (real y)
    let q := load (real L) (real ((gain u).re+s))
    (gain (f.reflect n (real x))).re≤(gain (f.path k (real x) q)).re := by
  intro u q
  have i : mag (real x)≤1 := by rw [magReal e.xp];exact le_trans e.order e.yp
  have j : mag (real y)≤1 := by rw [magReal (le_trans e.xp e.order)];exact e.yp
  have qp : 0<(gain u).re+s := by
    have t : 1≤2*(gain u).re := ((p.advanced k).near j).1
    have := e.hp;grind
  have lp : 0<L := by have := e.hp;grind
  have qn : mag q<1 := trueLoad lp qp
  have qm : q.im=0 := loadReal _ _
  have l := (p.advanced k).tinyR i
  have a : q.re≤((f.exit k).reflect n (real x)).re := by
    apply compareLoad lp qp (realR _ _ _) (by grind)
    have t := (p.advanced k).idealEnd e
    unfold u;grind
  have b := p.monotone e.xp (le_trans e.order e.yp) k (le_of_lt qn)
    ((p.advanced k).unitR i) qm (realR _ _ _) a
  rw [p.recovers i k] at b
  exact gainMono (realPath _ _ _ qm) (realR _ _ _) (p.interior i k qn)
    (by have := p.tinyR i;grind) b
theorem high (p : f.Good n) (l : mag z≤1) (k : Nat) (a : mag u≤1)
    (small : 16*mag z^k≤1) :
    mag (gain (f.path k z u)-gain (f.reflect n z))≤32*mag z^k := by
  have h := p.error l k a
  have e := p.tinyR l
  have t := floorSub (f.path k z u) (f.reflect n z)
  have i := gainStep (u:=f.path k z u) (v:=f.reflect n z) (by grind) (by grind)
  rw [show f.reflect n z-f.path k z u=real 0-(f.path k z u-f.reflect n z) by
    apply Bridge.ext <;> simp <;> grind,Pole.magNeg] at i
  grind
end Stage.Good
#print axioms Stage.Good.terminal
#print axioms Stage.Good.high
end Optical
