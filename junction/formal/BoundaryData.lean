import BernMain
import SmoothCoat
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

/-- Replace the first k cell increments by increments of the unit primitive.
    All subsequent increments remain those of the input speed. -/
noncomputable def pinned (k n : Nat) (X : R) (w : R → R) (i : Nat) :=
  data n X w i - data n X w (min i k) + point n X (min i k)

noncomputable def paint (k n : Nat) (X : R) (w : R → R) :=
  Bern.slope (pinned k n X w) (n+1) X⁻¹

theorem paintPoly (k n : Nat) (X : R) (w : R → R) : Polynomial (paint k n X w) :=
  .mul (.const _) (polynomial (Bern.diff (pinned k n X w)) n X⁻¹)

theorem atRoot (p : 0<X) (u : 0<k) (n : Nat) (w : R → R) : paint k n X w 0=1 := by
  unfold paint Bern.slope
  rw [Semiring.mul_zero, atZero]
  unfold Bern.diff pinned
  rw [Nat.min_eq_left (show 0+1≤k by omega),Nat.min_eq_left (show 0≤k by omega)]
  have := point_step X n 0
  have := factor_eq p n
  grind

theorem pinnedRange (p : Segment w X K) (k n i : Nat) (hi : i≤n) :
    mesh n X≤Bern.diff (pinned k n X w) i ∧ Bern.diff (pinned k n X w) i≤mesh n X*K := by
  by_cases h : i<k
  · unfold Bern.diff pinned
    rw [Nat.min_eq_left (show i+1≤k by omega),Nat.min_eq_left (show i≤k by omega)]
    have v : Inside X 0:=⟨le_refl _,le_of_lt p.len⟩
    have := mul_le_mul_of_nonneg_left (le_trans (p.speed.floor 0 v) (p.upper 0 v))
      (le_of_lt (mesh_pos p.len n))
    have := point_step X n i
    grind
  have z:=Bern.diff_range p n i hi
  unfold Bern.diff at *
  unfold pinned
  rw [Nat.min_eq_right (show k≤i+1 by omega),Nat.min_eq_right (show k≤i by omega)]
  grind

theorem paintRange (p : Segment w X K) (k n : Nat) (l : Inside X x) :
    1≤paint k n X w x ∧ paint k n X w x≤K := by
  have u := Bern.unit p.len l
  have v := Bern.range u.1 u.2 (pinnedRange p k n)
  have r := le_of_lt (mul_pos (cast_pos n) (inv_pos_iff.mpr p.len))
  have q := mul_le_mul_of_nonneg_left v.1 r
  have j := mul_le_mul_of_nonneg_left v.2 r
  rw [factor_eq p.len n] at q
  rw [←Semiring.mul_assoc, factor_eq p.len n, Semiring.one_mul] at j
  exact ⟨q,j⟩

theorem paintSegment (p : Segment w X K) (k n : Nat) : Segment (paint k n X w) X K :=
  ⟨p.complete,p.len,⟨(paintPoly k n X w).reg p.complete X, fun _ l => (paintRange p k n l).1⟩,
    fun _ l => (paintRange p k n l).2⟩

#print axioms atRoot
#print axioms paintSegment
end Boundary

end Optical.Taper
