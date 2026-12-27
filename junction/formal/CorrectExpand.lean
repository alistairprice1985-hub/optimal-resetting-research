import CorrectGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
/-- A quadratic truncation of W₀ and the normalized short resolvent.
Only the omitted path terms times φ must be nondecreasing. -/
structure Expansion (G : R → Jet R) (b h : R) where
  φ : R → R
  α : R
  p : R
  q : R
  w : R
  C : R
  tail : R → R
  gap : p-α=h
  ap : 0 ≤ α
  pp : 0 ≤ p
  wp : 0 ≤ w
  cp : 0 ≤ C
  eq : ∀ x, 0 ≤ x → x ≤ b →
    (G x).v=(1+α*x+w*x^2)*φ x+tail x
  one : ∀ x, 0 ≤ x → x ≤ b → φ x ≤ 1
  line : ∀ x, 0 ≤ x → x ≤ b → 1-p*x ≤ φ x
  second : ∀ x, 0 ≤ x → x ≤ b →
    1-p*x+q*x^2-C*x^3 ≤ φ x ∧ φ x ≤ 1-p*x+q*x^2
  mono : ∀ x, 0 ≤ x → x ≤ b → tail x ≤ tail b

namespace Expansion
variable (f : Expansion G b h)
def quadratic := f.q+f.w-f.α*f.p-(f.C+f.w*f.p)*b
def allowance := f.q+f.w

theorem bottom (l : 0 ≤ b) :
    1-h*b+f.quadratic*b^2+f.tail b ≤ (G b).v := by
  have := (f.second b l (le_refl _)).1
  have := mul_le_mul_of_nonneg_left (f.line b l (le_refl _))
    (mul_nonneg f.ap l)
  have := mul_le_mul_of_nonneg_left (f.line b l (le_refl _))
    (mul_nonneg f.wp (sq_nonneg (a:=b)))
  rw [f.eq b l (le_refl _)]
  have := congrArg (· * b) f.gap
  unfold quadratic
  grind

theorem upper (hp : 0 ≤ h) (l : 0 ≤ s) (u : s ≤ b) :
    (G s).v ≤ 1+f.allowance*s^2+f.tail b := by
  have := (f.second s l u).2
  have := mul_le_mul_of_nonneg_left (f.one s l u) (mul_nonneg f.ap l)
  have := mul_le_mul_of_nonneg_left (f.one s l u) (mul_nonneg f.wp (sq_nonneg (a:=s)))
  have := f.mono s l u
  have e := mul_nonneg hp l
  rw [←f.gap] at e
  rw [f.eq s l u]
  unfold allowance
  grind

theorem diff (hp : 0 ≤ h) (l : 0 ≤ s) (u : s ≤ b) :
    (G s).v-(G b).v ≤ h*b-f.quadratic*b^2+f.allowance*s^2 := by
  have := f.bottom (le_trans l u)
  have := f.upper hp l u
  grind

theorem at0 (hp : 0 ≤ h) (l : 0 ≤ b) (j : (G 0).v=1) :
    1-(G b).v ≤ h*b-f.quadratic*b^2 := by
  have := f.diff hp (le_refl _) l
  rw [j] at this
  grind
#print axioms diff
end Expansion
end Correct
