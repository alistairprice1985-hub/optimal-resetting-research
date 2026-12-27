import LensGeometry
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

theorem rateGerm (B : R) (z : C R) (n : Nat) : Germ n (rate B) z :=
  (Germ.const (real B⁻¹)).mul ((Germ.id.mul Germ.id).sub (Germ.const (real (1:R))))

theorem Region.forward (h : Region d u z) : u*(real 1+real d*z)=real d*z-real 1 := by
  have a := congrArg (fun v => v.re) h.eq
  have b := congrArg (fun v => v.im) h.eq
  apply Bridge.ext <;>simp at a b ⊢ <;>grind

theorem Region.control (h : Region d u z) :
    16≤mag z ∧ 15≤mag (z-real 1) ∧ mag z≤2*mag (z-real 1) := by
  have := h.large
  have := (coordinates z).1
  have x := floorSub z (real 1)
  rw [magReal zero_le_one] at x
  grind

theorem Region.nonnegative (h : Region d u z) (k : 0<B) : 0≤(rate B z).re := by
  have := mul_nonneg (le_of_lt (inv_pos_iff.mpr k)) h.acc
  unfold rate;rw [mulRe,realRe,realIm];grind

theorem Region.cap (h : Region d u z) (o : 0<d) (l : 32*d≤1) (k : 0<B)
    (i : 80≤B*d^2) : 16*mag (rate B z)≤1 := by
  have e := mul_nonneg (le_of_lt o) (magNN z)
  have := powWeak e h.high 2
  have := mul_le_mul_of_nonneg_right l (le_of_lt o)
  have w := magSub (z*z) (real 1)
  rw [magReal zero_le_one,magMul] at w
  have := mul_le_mul_of_nonneg_right w (sq_nonneg (a:=d))
  have j := mul_pos o o
  apply (mul_le_mul_iff_of_pos_left (mul_pos k j)).mp
  unfold rate
  rw [magMul,magReal (le_of_lt (inv_pos_iff.mpr k))]
  have := congrArg (fun x => x*(d*d)*mag (z*z-real 1)) (Field.mul_inv_cancel (show B≠0 by grind))
  grind

theorem rate_real (e : B*r=x^2-1) (k : 0<B) : rate B (real x)=real r := by
  have := congrArg (fun t => B⁻¹*t) e
  have := congrArg (fun t => r*t) (Field.inv_mul_cancel (show B≠0 by grind))
  unfold rate;apply Bridge.ext <;>simp <;>grind

theorem freq_real (i : 4*mag (real y)≤1) (o : 0<d)
    (e : x*(d*(1-y))=1+y) : freq d (real y)=real x := by
  apply Pole.cancel (q:=real d*(real 1-real y)) (by
    rw [magMul,magReal (le_of_lt o)]
    exact mul_pos o (by have := floorOne i;grind))
  rw [freqEq o i];apply Bridge.ext <;>simp <;>grind
#print axioms Region.cap
end Optical.Lens
