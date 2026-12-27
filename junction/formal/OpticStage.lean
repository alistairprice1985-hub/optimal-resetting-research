import OpticCombine
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
structure Stage (R : Type) where
  P : Nat → R
  Q : Nat → R
  d : R

namespace Stage
variable (f : Stage R)
def coeff := f.P 0*f.d⁻¹
def budget (n : Nat) := cost f.P (n+1)+cost f.Q (n+1)
def next : Stage R :=
  ⟨combine (drop f.P) f.Q f.coeff,combine f.Q (drop f.P) f.coeff,f.d-f.coeff*f.P 0⟩
def A (n : Nat) (z : C R) := valP f.P (n+1) z
def D (n : Nat) (z : C R) := real f.d+z*valP f.Q (n+1) z
def reflect (n : Nat) (z : C R) := Pole.quot (f.A n z) (f.D n z)

structure Good (n : Nat) : Prop where
  num : stop (n+1) f.P
  den : stop (n+1) f.Q
  gap : 1+2*f.budget n≤f.d
  small : 512*f.budget n≤1

theorem nn (n : Nat) : 0≤f.budget n := by
  unfold budget
  have := costNN f.P (n+1)
  have := costNN f.Q (n+1)
  grind

theorem head (n : Nat) : norm (f.P 0)≤f.budget n := by
  rw [budget,cost]
  have := costNN (drop f.P) n
  have := costNN f.Q (n+1)
  grind
variable {f}
namespace Good
theorem floor (p : f.Good n) : 1≤f.d := by have := p.gap;have := f.nn n;grind
theorem divide (p : f.Good n) : f.coeff*f.d=f.P 0 := by
  rw [coeff,Semiring.mul_assoc,Field.inv_mul_cancel (by have := p.floor;grind),Semiring.mul_one]
theorem normDiv (p : f.Good n) : norm f.coeff*f.d=norm (f.P 0) := by
  rw [←normPos (by have := p.floor;grind : 0≤f.d),←normMul,p.divide]
theorem fee (p : f.Good n) : norm f.coeff≤f.budget n := by
  have := mul_le_mul_of_nonneg_left p.floor (normNN f.coeff)
  rw [p.normDiv] at this
  have := f.head n
  grind
theorem loss (p : f.Good n) : f.next.budget n+norm f.coeff≤f.budget n := by
  have i := costCombine (drop f.P) f.Q f.coeff (n+1)
  have j := costCombine f.Q (drop f.P) f.coeff (n+1)
  have a := (extensionP p.num.dropUp (real 0)).1
  rw [a] at i j
  have h : cost (drop f.P) n+cost f.Q (n+1)+1≤f.d := by
    have l := p.gap
    have m := f.nn n
    have := normNN (f.P 0)
    rw [budget,cost] at l m
    grind
  have k := mul_le_mul_of_nonneg_left h (normNN f.coeff)
  rw [p.normDiv] at k
  rw [budget,budget]
  change cost (combine (drop f.P) f.Q f.coeff) (n+1)+cost (combine f.Q (drop f.P) f.coeff) (n+1)+norm f.coeff≤norm (f.P 0)+cost (drop f.P) n+cost f.Q (n+1)
  grind
theorem step (p : f.Good n) : f.next.Good n := by
  have a := p.loss
  have i := p.small
  have j := normNN f.coeff
  have h := mul_le_mul_of_nonneg_left (f.head n) j
  have u := mul_le_mul_of_nonneg_left (show f.budget n≤1 by grind) j
  rw [←normMul] at h
  have y := (normSides (f.coeff*f.P 0)).2
  have z := p.gap
  exact ⟨p.num.dropUp.weaken.combo p.den _,p.den.combo p.num.dropUp.weaken _,
    by change 1+2*f.next.budget n≤f.d-f.coeff*f.P 0;grind,by grind⟩
end Good
end Stage
#print axioms Stage.Good.step
end Optical
