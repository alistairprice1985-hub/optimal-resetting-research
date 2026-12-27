import Coexist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}

/-- Nonnegative continuous series tails starting with 1/8! and 1/7!. -/
structure Path (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (Y : R) where
  pc : R → R
  sc : R → R
  cp : Cont Y (fun _ r => pc r)
  cs : Cont Y (fun _ r => sc r)
  np : ∀ r, 0 ≤ r → 0 ≤ pc r
  ns : ∀ r, 0 ≤ r → 0 ≤ sc r

namespace Path
variable (a : Path R Y)

def P : Series R := ⟨fun _ => 1/2,fun _ => 1/24,fun _ r => 1/720+r*a.pc r⟩
def S : Series R := ⟨fun _ => 1,fun _ => 1/6,fun _ r => 1/120+r*a.sc r⟩
def W : Series R := a.P.add a.P

theorem pg : a.P.Good Y :=
  ⟨Cont.const _, Cont.const _,(Cont.const _).add (Cont.rate.mul a.cp)⟩
theorem sg : a.S.Good Y :=
  ⟨Cont.const _, Cont.const _,(Cont.const _).add (Cont.rate.mul a.cs)⟩

theorem w0 (y : R) : a.W.v y = 1 ∧ a.W.d y = 1/12 := by
  have e2 : (2:R)*(1/2) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have e12 : (12:R)*(1/12) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have e24 : (24:R)*(1/24) = 1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  simp only [W,P,Series.add]
  grind

theorem path (y : R) (hr : 0 ≤ r) :
    1/2+r*(1/24) ≤ a.P.atR y r ∧ 1+r*(1/6) ≤ a.S.atR y r ∧ 1+r*(1/12) ≤ a.W.atR y r := by
  have p := mul_nonneg hr (a.np _ hr)
  have s := mul_nonneg hr (a.ns _ hr)
  have p0 := frac (show (0:R)<720 by grind)
  have s0 := frac (show (0:R)<120 by grind)
  have := mul_nonneg hr (mul_nonneg hr (show 0 ≤ 1/720+r*a.pc r by grind))
  have := mul_nonneg hr (mul_nonneg hr (show 0 ≤ 1/120+r*a.sc r by grind))
  have u := a.w0 y
  simp only [W,Series.add,P] at u
  simp only [W,Series.add,Series.atR,Series.gap,P,S]
  grind

#print axioms path
end Path
end Cr
