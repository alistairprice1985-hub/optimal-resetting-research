import LensSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

open Witness
def freq (d : R) (u : C R) := (real 1+u)*recip (real d*(real 1-u))
def rate (B : R) (z : C R) := real B⁻¹*(z*z-real 1)

structure Region (d : R) (u z : C R) : Prop where
  disk : 4*mag u≤1
  eq : z*(real d*(real 1-u))=real 1+u
  left : 1≤2*d*z.re
  large : 16≤z.re
  high : d*mag z≤2
  acc : 0≤(z*z-real 1).re

theorem floorOne (i : 4*mag u≤1) : 3≤4*mag (real 1-u) ∧ 3≤4*mag (real 1+u) := by
  have a := floorSub (real 1) u
  have b := floorAdd (real 1) u
  rw [magReal zero_le_one] at a b
  grind

theorem positiveSq (j : 0<mag z) : 0<sqn z := by
  unfold sqn;rw [←magSq];have := mul_pos j j;grind

theorem denom (l : 0<d) (i : 4*mag u≤1) : 0<sqn (real d*(real 1-u)) := by
  apply positiveSq;rw [magMul,magReal (le_of_lt l)]
  exact mul_pos l (by have := floorOne i;grind)

theorem freqGerm (l : 0<d) (i : 4*mag u≤1) (n : Nat) : Germ n (freq d) u :=
  ((Germ.const (real (1:R))).add Germ.id).mul ((recipGerm (denom l i)).comp (g:=fun z => real d*(real 1-z))
    ((Germ.const (real d)).mul ((Germ.const (real (1:R))).sub Germ.id)))

theorem freqEq (l : 0<d) (i : 4*mag u≤1) :
    freq d u*(real d*(real 1-u))=real 1+u := by
  unfold freq
  rw [show ∀ a b:C R,a*recip b*b=a*(b*recip b) by
    intros;apply Bridge.ext <;>simp <;>grind,recipMul (denom l i)]
  apply Bridge.ext <;>simp <;>grind

theorem project (l : 0<d) (e : z*(real d*(real 1-u))=real 1+u) (i : 4*mag u≤1) :
    1≤2*d*z.re ∧ -(2*z.re)≤3*z.im ∧ 3*z.im≤2*z.re := by
  let J := d*(1-2*u.re+(mag u)^2)
  have h := congrArg (fun t => t.re) e
  have g := congrArg (fun t => t.im) e
  simp only [mulRe,mulIm,realRe,realIm,subRe,subIm,addRe,addIm] at h g
  have a : J*z.re=1-(mag u)^2 := by unfold J;rw [magSq];grind
  have b : J*z.im=2*u.im := by unfold J;rw [magSq];grind
  have := coordinates u
  have := mul_le_mul_of_nonneg_right i (magNN u)
  have k : 0<J := by
    unfold J
    have := sq_nonneg (a:=mag u)
    exact mul_pos l (by grind)
  have m := mul_le_mul_of_nonneg_left (show 1-2*u.re+(mag u)^2≤2 by grind) (le_of_lt l)
  change J≤d*2 at m
  have y : 0≤z.re := by
    apply (mul_le_mul_iff_of_pos_left k).mp;grind
  have := mul_le_mul_of_nonneg_right m y
  refine ⟨?_,(mul_le_mul_iff_of_pos_left k).mp (by grind),(mul_le_mul_iff_of_pos_left k).mp (by grind)⟩
  have w : 4*J≤7*d := by
    have := mul_le_mul_of_nonneg_left (show 4*(1-2*u.re+(mag u)^2)≤7 by grind) (le_of_lt l)
    unfold J;grind
  have := mul_le_mul_of_nonneg_right w y
  grind

theorem region (l : 0<d) (h : 32*d≤1) (i : 4*mag u≤1) : Region d u (freq d u) := by
  let z := freq d u
  have e := freqEq l i
  obtain ⟨a,b,c⟩ := project l e i
  have k : 0≤z.re := by unfold z;grind
  have := mul_le_mul_of_nonneg_right h k
  have v : 16≤z.re := by unfold z at *;grind
  refine ⟨i,e,a,v,?_,?_⟩
  · have t := congrArg mag e
    rw [magMul,magMul,magReal (le_of_lt l)] at t
    have y := magAdd (real 1) u
    rw [magReal zero_le_one] at y
    have := mul_le_mul_of_nonneg_left (floorOne i).1 (mul_nonneg (magNN (freq d u)) (le_of_lt l))
    grind
  change 0≤(z*z-real 1).re
  have := mul_nonneg (show 0≤2*z.re-3*z.im by unfold z;grind)
    (show 0≤2*z.re+3*z.im by unfold z;grind)
  have := mul_le_mul_of_nonneg_right v k
  simp only [subRe,mulRe,realRe];grind
#print axioms region
end Optical.Lens
