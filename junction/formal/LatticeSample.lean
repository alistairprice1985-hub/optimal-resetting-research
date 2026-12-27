import LatticeChart
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

structure Sample (h B : R) (P W : C R) : Prop where
  cap : mag P≤B
  disk : mag W≤1
  first : mag (real 1-W)≤4*h*B
  second : mag ((real 1-W)-real (2*h)*P)≤16*h^2*B^2

structure Samples (h B r : R) (P Q W Z : C R) : Prop where
  left : Sample h B P W
  right : Sample h B Q Z
  base : mag (P-Q)≤2*B*r
  dist : mag (W-Z)≤8*h*B*r
  inc : mag (((real 1-W)-real (2*h)*P)-((real 1-Z)-real (2*h)*Q))≤32*h^2*B^2*r

theorem scaleMag (c : Clock a h n) (z : C R) : mag (real (1-a)*z)=(1-a)*mag z := by
  rw [magMul,magReal (by have := c.range;grind)]

theorem normalizeError (c : Clock a h n) (P W : C R) :
    real (1-a)*(normalized a W-P)=real 1-W-real (2*h)*P+real (h*(1-a))*P := by
  rw [show ∀ x y z:C R,x*(y-z)=x*y-x*z by intros;apply Bridge.ext <;> simp <;> grind,normEq c.range.2.1]
  have := congrArg (fun x => x*P.re) c.eq
  have := congrArg (fun x => x*P.im) c.eq
  apply Bridge.ext <;> simp <;> grind

theorem Sample.node (e : Sample h B P W) (c : Clock a h n) (b : 1≤B)
    (i : Chart 1 P u) : Node a h B P u (normalized a W) (delayMap a W) := by
  obtain ⟨l,v,j,k⟩ := c.range
  have x := mul_nonneg (le_of_lt c.pos) (show 0≤B by grind)
  have y := mul_nonneg (le_of_lt c.pos) (show 0≤1-a by grind)
  refine ⟨i,delayed l v e.disk,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
    rw [←scaleMag c,normEq v]
    have := mul_le_mul_of_nonneg_right j (show 0≤B by grind)
    exact le_trans e.first (by grind)
  apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
  rw [←scaleMag c,normalizeError c]
  have t := cprod (le_refl (mag (real (h*(1-a))))) e.cap
  rw [magReal y] at t
  have := mul_le_mul_of_nonneg_right j (mul_nonneg (le_of_lt c.pos) (sq_nonneg (a:=B)))
  have := mul_nonneg y (mul_nonneg (show 0≤B by grind) (show 0≤B-1 by grind))
  have := mul_nonneg y (sq_nonneg (a:=B))
  exact le_trans (cnorm e.second t) (by grind)

variable {Z : C R}
theorem Samples.toPair (e : Samples h B r P Q W Z) (c : Clock a h n) (b : 1≤B)
    (i : Chart 1 P u) (j : Chart 1 Q v) (o : 0≤r) :
    Pair u v (delayMap a W) (delayMap a Z) (16*B) (600*h*B^3) r := by
  obtain ⟨l,y,k,_⟩ := c.range
  have t := mul_nonneg (le_of_lt c.pos) (show 0≤1-a by grind)
  have w := mul_nonneg (show 0≤B by grind) o
  apply (e.left.node c b i).pair (e.right.node c b j) c b o e.base
  · apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
    rw [←scaleMag c,show ∀ x y z:C R,x*(y-z)=x*y-x*z by
      intros;apply Bridge.ext <;> simp <;> grind,normEq y,normEq y,
      show real 1-W-(real 1-Z)=real 0-(W-Z) by apply Bridge.ext <;> simp <;> grind,Pole.magNeg]
    have := mul_le_mul_of_nonneg_right k w
    exact le_trans e.dist (by grind)
  apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
  rw [←scaleMag c,show ∀ x y z:C R,x*(y-z)=x*y-x*z by
    intros;apply Bridge.ext <;> simp <;> grind,normalizeError c,normalizeError c,
    show ∀ x y z:C R,x+z*P-(y+z*Q)=x-y+z*(P-Q) by
      intros;apply Bridge.ext <;> simp <;> grind]
  have g := cprod (le_refl (mag (real (h*(1-a))))) e.base
  rw [magReal t] at g
  have := mul_nonneg t (mul_nonneg (show 0≤B-1 by grind) w)
  have := mul_le_mul_of_nonneg_right k (mul_nonneg (le_of_lt c.pos) (mul_nonneg (show 0≤B by grind) w))
  have := mul_nonneg t (mul_nonneg (show 0≤B by grind) w)
  exact le_trans (cnorm e.inc g) (by grind)

#print axioms Samples.toPair

end Optical.Lattice
