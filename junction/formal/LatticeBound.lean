import LatticeSum
import LatticeLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem waveOrigin (a : R) (q : 0≤a) (w : a≤1) (p : Nat → R) (m : Nat) :
    norm (wave a p m 0)≤cost p m := by
  induction m generalizing p with
  | zero => rw [wave,cost,normPos (le_refl _)];exact le_refl _
  | succ m ih =>
    have r := ih (drop p)
    have t := normSides (p 0)
    have u := normSides (wave a (drop p) m 0)
    have y := mul_le_mul_of_nonneg_left u.1 q
    have z := mul_le_mul_of_nonneg_left u.2 q
    have := mul_le_mul_of_nonneg_right w (normNN (wave a (drop p) m 0))
    rw [wave,sectionAt,cost];apply normOf <;>grind

theorem originBound (c : Clock a h n) (g : Size p m n γ) :
    norm (synth a p m 0)≤2*γ := by
  apply le_trans (waveOrigin a c.range.1 (le_of_lt c.range.2.1) p m)
  apply sq_le (by have := g.pos;grind)
  have := costSq p m
  have := mul_le_mul_of_nonneg_right (show (m:R)≤3*(n:R) by
    have := c.one;have := g.width;grind) (energyNN p m)
  have := g.energy
  have := sq_nonneg (a:=γ)
  grind

theorem tailBound (c : Clock a h n) (g : Size p m n γ) (N : Nat) :
    cost (drop (synth a p m)) N≤15*γ := by
  let l := h*(n:R)
  have w : 0<l := c.scale
  have j := weightedSum w (drop (synth a p m)) γ N
  have u := low c g N
  have v := mul_le_mul_of_nonneg_left (high c g N) (le_of_lt w)
  have r := mul_nonneg (le_of_lt w) (sq_nonneg (a:=γ))
  have y := mul_nonneg r (le_of_lt (inv_pos_iff.mpr
    (show 0<1+l*(N:R) by have := mul_nonneg (le_of_lt w) (cast_nn N);grind)))
  apply (mul_le_mul_iff_of_pos_left (mul_pos (show 0<32*l by grind) g.pos)).mp
  unfold l at *
  grind

theorem wiener (c : Clock a h n) (g : Size p m n γ) (N : Nat) :
    cost (synth a p m) N ≤ 17*γ := by
  cases N with
  | zero => rw [cost];have := g.pos;grind
  | succ N =>
    rw [cost]
    have := tailBound c g N
    have := originBound c g
    grind

#print axioms wiener

end Optical.Lattice
