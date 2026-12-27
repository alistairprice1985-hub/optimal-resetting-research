import BoundaryData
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

theorem integral (p : Segment w X K) (k n : Nat) (l : Inside X x) :
    I (paint k n X w) x = Bern.B (pinned k n X w) (n+1) (X⁻¹*x) := by
  have z := (Bern.derivative p.complete X (pinned k n X w) (n+1) X⁻¹).eqn x l
  have a : pinned k n X w 0=0 := by
    unfold pinned;rw [Nat.min_eq_left (Nat.zero_le _)]
    unfold point;rw [Semiring.natCast_zero];grind
  rw [Semiring.mul_zero,atZero,a] at z
  unfold paint
  grind

theorem changeData (p : Segment w X K) (hi : i≤n+1)
    (t : K*mesh n X*(k:R)≤e) :
    -e≤data n X w i-pinned k n X w i ∧ data n X w i-pinned k n X w i≤e := by
  have u:=point_range (n:=n) (i:=min i k) p.len (by omega)
  have a:=increments p (le_refl _) u.1 u.2
  rw [p.speed.variation.zero p.complete (le_of_lt p.len)] at a
  have v := mul_le_mul_of_nonneg_left (Bern.castLe (show min i k≤k by omega))
    (le_of_lt (mul_pos p.bound (mesh_pos p.len n)))
  have d : 0≤e := le_trans (mul_nonneg (le_of_lt (mul_pos p.bound (mesh_pos p.len n)))
    (cast_nn k)) t
  unfold pinned data
  have b:=u.1
  unfold point at *
  grind

theorem primitiveClose (p : Segment w X K) (d : 0<e) (q : Enough n X K e)
    (t : K*mesh n X*(k:R)≤e) : nearWeight X (e+e) w (paint k n X w) := by
  intro x l
  have v:=Bern.close p d q l
  rw [integral p k n l]
  rw [Bern.primitive p n l] at v
  have b:=Bern.unit p.len l
  have := Bern.uniform (n:=n+1) b.1 b.2 (fun _ hi=>changeData p hi t)
  grind (ematch := 0)

#print axioms primitiveClose
end Boundary

end Optical.Taper
