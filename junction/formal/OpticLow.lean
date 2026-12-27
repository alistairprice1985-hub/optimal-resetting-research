import OpticError
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
variable {js : List (Tile R)}
theorem Plan.passive (m : Plan p n d y) (h : 0<z.re) (i : 0≤dot z V) (k : Nat) :
    0<dot z (finishLoad p n d y k V) := by
  have l : mag (real y)≤1 := by rw [magReal (le_of_lt m.yp)];exact m.yc
  have a : 0<reference ((grid p n).exit k) n y := by
    have := ((m.good.advanced k).near l).1;unfold reference;grind
  have b : 0<(density p n d y k)⁻¹ := by
    have := (m.endCap k).1
    apply (mul_lt_mul_iff_of_pos_right this).mp
    rw [Field.inv_mul_cancel (by grind)];grind
  have e := mul_pos h a
  have s := mul_nonneg (le_of_lt b) i
  unfold dot at s
  unfold finishLoad dot
  simp only [addRe,addIm,mulRe,mulIm,realRe,realIm];grind

theorem Ordered.low (o : Ordered p n d y k js) (m : Plan p n d y)
    (hc : CompleteUnit R) (e : Signal (real L) (real x) (real 1) v U (real h*U) js)
    (τ : Delay x y (L-1)) (j : 8*(L-1)≤h) :
    (approxArm p n d y (real L) (real x)).re≤v.re := by
  have a := τ.hp
  have lp : 0<L := by grind
  have l : mag (real x)≤1 := by rw [magReal τ.xp];exact le_trans τ.order τ.yp
  have r : 0≤dot (real L) (real h) := by
    unfold dot;simp only [realRe,realIm]
    have := mul_nonneg (le_of_lt lp) (show 0≤h by grind);grind
  have eq := o.delta m hc e (le_of_lt lp) l (m.passive lp r k)
  let s := (density p n d y k)⁻¹*h
  have g : 2*(L-1)≤s := by
    have b := m.endCap k
    apply (mul_le_mul_iff_of_pos_left b.1).mp
    unfold s
    rw [←Semiring.mul_assoc (a:=density p n d y k) (b:=(density p n d y k)⁻¹),Field.mul_inv_cancel (by grind)]
    have := mul_le_mul_of_nonneg_right b.2 a;grind
  have t : finishLoad p n d y k (real h)=real (reference ((grid p n).exit k) n y+s) := by
    unfold finishLoad s;apply Bridge.ext <;> simp <;> grind
  dsimp only at eq
  rw [t] at eq
  have d0 := congrArg C.re eq
  simp only [mulRe,mulIm,realRe,realIm,subRe] at d0
  have w := mul_le_mul_of_nonneg_left (m.good.terminal τ k g) (le_of_lt (mul_pos m.ampPos lp))
  unfold reference at d0
  grind
#print axioms Ordered.low
end Optical
