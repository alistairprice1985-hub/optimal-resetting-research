import OpticResponse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def approxArm (p : Nat → R) (n : Nat) (d y : R) (z W : C R) :=
  real d*(z*(real 1+valP p (n+1) W)-(real 1+valP p (n+1) (real y)))
theorem refReal (f : Stage R) (n : Nat) (y : R) :
    real (reference f n y)=gain (f.reflect n (real y)) :=
  Bridge.ext rfl (gainReal (Stage.Good.realR _ _ _)).symm
variable {js : List (Tile R)}
theorem Ordered.delta (o : Ordered p n d y k js) (m : Plan p n d y)
    (hc : CompleteUnit R) (e : Signal z W (real 1) v U (V*U) js)
    (h : 0≤z.re) (i : mag W≤1) (j : 0<dot z (finishLoad p n d y k V)) :
    let f := grid p n
    let q := load z (finishLoad p n d y k V)
    v-approxArm p n d y z W=real (amp p d)*z*(gain (f.path k W q)-gain (f.reflect n W)) := by
  have u : mag (real y)≤1 := by rw [magReal (le_of_lt m.yp)];exact m.yc
  rw [o.transfer m hc e h i j,refReal,approxArm,←gridValue m.costCap i,←gridValue m.costCap u]
  unfold amp
  apply Bridge.ext <;> simp <;> grind

theorem Ordered.high (o : Ordered p n d y k js) (m : Plan p n d y)
    (hc : CompleteUnit R) (e : Signal z W (real 1) v U (V*U) js)
    (h : 0≤z.re) (i : mag W≤1) (j : 0<dot z (finishLoad p n d y k V))
    (small : 16*mag W^k≤1) :
    mag (v-approxArm p n d y z W)≤96*mag z*mag W^k := by
  have u := m.good.high i k (le_of_lt (loadDisk j)) small
  rw [o.delta m hc e h i j,magMul,magMul,magReal (le_of_lt m.ampPos)]
  have g := mul_le_mul_of_nonneg_left u (mul_nonneg (le_of_lt m.ampPos) (magNN z))
  have b : amp p d≤3 := by have := m.normBound;unfold amp;grind
  have w := mul_le_mul_of_nonneg_right b (mul_nonneg (magNN z)
    (show 0≤32*mag W^k by exact le_trans (magNN _) u))
  grind
#print axioms Ordered.high
end Optical
