import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Q where
  n : Nat
  d : Nat
  pn : 0 < n
  pd : 0 < d

namespace Q
def lit (n : Nat) (h : 0 < n := by decide +kernel) : Q := ⟨n,1,h,by decide⟩
def sum (a b : Q) : Q :=
  ⟨a.n*b.d+b.n*a.d,a.d*b.d,Nat.add_pos_left (Nat.mul_pos a.pn b.pd) _,Nat.mul_pos a.pd b.pd⟩
def product (a b : Q) : Q :=
  ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.pn b.pn,Nat.mul_pos a.pd b.pd⟩
def quotient (a b : Q) : Q :=
  ⟨a.n*b.d,a.d*b.n,Nat.mul_pos a.pn b.pd,Nat.mul_pos a.pd b.pn⟩
instance : Add Q := ⟨sum⟩
instance : Mul Q := ⟨product⟩
instance : Div Q := ⟨quotient⟩
def val (R : Type) [Field R] (a : Q) : R := (a.n:R)*(a.d:R)⁻¹

theorem natPos {n : Nat} (h : 0 < n) : (0:R) < (n:R) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have := natCast_nonneg (R:=R) (a:=n)
    rw [Semiring.natCast_succ]
    grind

theorem cast_lt {a b : Nat} (h : a < b) : (a:R) < (b:R) := by
  have u := natPos (R:=R) (n:=b-a) (by omega)
  have e := Semiring.natCast_add (α:=R) a (b-a)
  rw [show a+(b-a)=b by omega] at e
  grind

theorem pos (a : Q) : 0 < a.val R :=
  mul_pos (natPos a.pn) (inv_pos_iff.mpr (natPos a.pd))

theorem times (a : Q) : a.val R * (a.d:R) = (a.n:R) := by
  unfold val
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show (a.d:R) ≠ 0 from by have := natPos (R:=R) a.pd; grind)]
  grind

theorem unique (a : Q) (z : R) (h : z * (a.d:R) = (a.n:R)) : a.val R = z := by
  have i := times (R:=R) a
  have := natPos (R:=R) a.pd
  apply le_antisymm
  · apply (mul_le_mul_iff_of_pos_right this).mp; grind
  · apply (mul_le_mul_iff_of_pos_right this).mp; grind

theorem lt (a b : Q) (h : a.n*b.d < b.n*a.d) : a.val R < b.val R := by
  have e := cast_lt (R:=R) h
  rw [Semiring.natCast_mul,Semiring.natCast_mul,←times,←times (R:=R) b] at e
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (natPos (R:=R) a.pd) (natPos b.pd))).mp
  grind

theorem add (a b : Q) : val R (a+b) = a.val R + b.val R := by
  apply unique
  change _ * (↑(a.d*b.d):R) = ↑(a.n*b.d+b.n*a.d)
  rw [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_mul,←times,←times (R:=R) b]
  grind

theorem mul (a b : Q) : val R (a*b) = a.val R * b.val R := by
  apply unique
  change _ * (↑(a.d*b.d):R) = ↑(a.n*b.n)
  rw [Semiring.natCast_mul,Semiring.natCast_mul,←times,←times (R:=R) b]
  grind

theorem div (a b : Q) : val R (a/b) = a.val R / b.val R := by
  apply unique
  change _ * (↑(a.d*b.n):R) = ↑(a.n*b.d)
  rw [Semiring.natCast_mul,Semiring.natCast_mul,←times (R:=R) a,←times (R:=R) b,Field.div_eq_mul_inv]
  have i := Field.inv_mul_cancel (show b.val R ≠ 0 by have := b.pos (R:=R); grind)
  have := congrArg (· * (a.val R * (a.d:R) * (b.d:R))) i
  grind

theorem number (k : Nat) (h : 0 < k) : val R (lit k h) = (k:R) := by
  apply unique
  change _ * (↑(1:Nat):R) = ↑k
  rw [Semiring.natCast_one]
  grind
end Q
end Coexist
