import FineEnergy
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

structure Arc (D a : R) : Prop where
  lo : 0≤a
  hi : a<1
  weight : 1≤D*(1-a)

def factor (a y : R) := (y-a)*(1-a*y)⁻¹

theorem squareOne (g : x^2≤1) : norm x≤1 := by
  have :=sq_nonneg (a:=1-x);have :=sq_nonneg (a:=1+x)
  exact normOf (by grind) (by grind)

theorem Arc.pos (v : Arc D a) : 0<D := by
  apply (mul_lt_mul_iff_of_pos_right (show 0<1-a by have :=v.hi;grind)).mp
  have :=v.weight;grind

theorem Arc.den (v : Arc D a) (r : y≤1) : 0<1-a*y ∧ 1≤D*(1-a*y) := by
  have j:=mul_le_mul_of_nonneg_left r v.lo
  have l:=mul_le_mul_of_nonneg_left (show 1-a≤1-a*y by grind) (le_of_lt v.pos)
  have :=v.hi;have :=v.weight;grind

theorem Arc.eq (v : Arc D a) (r : y≤1) : factor a y*(1-a*y)=y-a := by
  unfold factor
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show 1-a*y≠0 by have :=v.den r;grind),
    Semiring.mul_one]

theorem Arc.bound (v : Arc D a) (r : norm y≤1) : norm (factor a y)≤1 := by
  have l:=normSides y
  have s:=v.hi
  have :=mul_nonneg (show 0≤1-a by grind) (show 0≤1+y by grind)
  have :=mul_nonneg (show 0≤1+a by have :=v.lo;grind) (show 0≤1-y by grind)
  have t:=v.eq (by grind : y≤1)
  have i:=(v.den (by grind : y≤1)).1
  exact normOf ((mul_le_mul_iff_of_pos_right i).mp (by grind))
    ((mul_le_mul_iff_of_pos_right i).mp (by grind))

theorem Arc.remaining (v : Arc D a) (w : mass p n≤1)
    (e : mass l n+(1-a^2)*t^2=mass p n+(1-a^2)*0^2) :
    mass l n≤1 ∧ norm ((1-a^2)*t)≤1 := by
  have z:=mulWeak v.lo v.lo (le_of_lt v.hi) (le_of_lt v.hi)
  have h:=mul_nonneg (show 0≤1-a^2 by grind) (sq_nonneg (a:=t))
  have i:=massNN l n
  have :=mul_nonneg (sq_nonneg (a:=a)) h
  exact ⟨by grind,squareOne (by grind)⟩

#print axioms Arc.remaining
end Fine

end Optical.Taper
