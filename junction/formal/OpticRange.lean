import OpticArc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
variable {q : R}
theorem Anchor.side (e : Anchor (x*a) q l b) (xp : 0<x) (j : Forward a s) : 1≤4*x*b ∧ x*b≤2 := by
  have h := j.area e.small.1 e.small.2 e.small.1 e.small.2
  have i := mul_pos xp e.bp
  have m := mul_le_mul_of_nonneg_left h.1 (le_of_lt i)
  have n := mul_le_mul_of_nonneg_left h.2 (le_of_lt i)
  have := e.scale
  grind
theorem reciprocalBounds (m : 0≤l) (i : 0≤slope l h L) (u : 0≤x) (v : x≤L) (b : R) :
    b≤reciprocal l b h x ∧ reciprocal l b h x≤reciprocal l b h L := by
  have d := segmentSlope m i u v
  have t := mul_nonneg u (show 0≤l+slope l h x by grind)
  have k := mul_nonneg (show 0≤L-x by grind) (show 0≤slope l h x+slope l h L by grind)
  unfold reciprocal;unfold slope at t k;grind
theorem arcBounds (e : Anchor (x*a) q l b) (xp : 0<x) (j : Forward a s)
    (m : -1≤512*(t*q) ∧ 512*(t*q)≤1) (h : 1≤t) (i : 0≤w) (k : w≤dist (x*a) q t) :
    x*t⁻¹≤2*(reciprocal l b (curve (x*a) q) w)⁻¹ ∧
    (reciprocal l b (curve (x*a) q) w)⁻¹≤4*x := by
  have u := e.endState m h
  rw [show x*a*t⁻¹=x*t⁻¹*a by grind] at u
  have h1 := Field.inv_mul_cancel (a:=t) (by grind)
  have i1 : 0<t⁻¹ := (mul_lt_mul_iff_of_pos_right (show 0<t by grind)).mp (by grind)
  have z := mul_pos xp i1
  have l1 := (e.side xp j).1
  have l2 := (u.side z j).2
  have d := reciprocalBounds e.lp u.lp i k b
  have n := mul_le_mul_of_nonneg_left d.2 (le_of_lt z)
  have p := mul_le_mul_of_nonneg_left d.1 (le_of_lt xp)
  have r := recPos e.lp u.lp e.bp i k
  constructor
  · apply (mul_le_mul_iff_of_pos_right r).mp
    rw [Semiring.mul_assoc (a:=(2:R)),Field.inv_mul_cancel (by intro y;rw [y] at r;grind)];grind
  apply (mul_le_mul_iff_of_pos_right r).mp
  rw [Field.inv_mul_cancel (by intro y;rw [y] at r;grind)];grind
#print axioms arcBounds
end Optical
