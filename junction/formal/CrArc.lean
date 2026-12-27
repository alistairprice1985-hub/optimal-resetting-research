import CrGreen
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}

/-- Constant underlying measure, moving positions. Operators map bounded
nonnegative functions into bounded nonnegative functions. -/
structure Arc (R E : Type) [Field R] [LE R] [LT R] (Y m : R) where
  A : R → Form R E
  B : E → E → R
  one : E
  f : R → R → E
  change : ∀ y, (A y).B = B
  fixed : ∀ y, (A y).one = one
  pos : 0 < m
  mass : B one one = m
  solve : ∀ y r, Inside Y y → 0 ≤ r → (A y).Satisfies r (f y r)
  bounded : E → R → Prop
  unit : bounded one 1
  small : ∀ y r, Inside Y y → 0 ≤ r → bounded (f y r) 1
  image : ∀ y v b, Inside Y y → bounded v b → bounded ((A y).G v) (m*b)
  bound : ∀ y v w a b, Inside Y y → bounded v a → bounded w b →
    0 ≤ B v ((A y).G w) ∧ B v ((A y).G w) ≤ m*m*a*b
  shift : ∀ y z v w a b d, Inside Y y → Inside Y z → bounded v a → bounded w b →
    y-d ≤ z → z ≤ y+d →
    -(m*m*a*b*d) ≤ B v ((A z).G w)-B v ((A y).G w) ∧
    B v ((A z).G w)-B v ((A y).G w) ≤ m*m*a*b*d

namespace Arc
variable (a : Arc R E Y m) {y z s : R}
def G (y : R) := (a.A y).G
def Z (y : R) := a.G y a.one
def rho (y r : R) := a.B (a.f y r) a.one
def sec (y r : R) := a.B (a.f y r) (a.G y (a.Z y))
def d1 (y : R) := a.B a.one (a.Z y)
def d2 (y : R) := a.B (a.Z y) (a.Z y)

theorem sym (y : R) (u v : E) : a.B u v = a.B v u := by
  have t := (a.A y).symmetric u v
  rwa [a.change] at t

theorem self (y : R) (u v : E) : a.B u (a.G y v) = a.B v (a.G y u) := by
  have t := (a.A y).selfadjoint u v
  rw [a.change] at t
  exact t

theorem move (y : R) (u v : E) : a.B u (a.G y v) = a.B (a.G y u) v :=
  (a.self y u v).trans (a.sym y _ _)

theorem weak (i : Inside Y y) (j : 0 ≤ r) (v : E) :
    a.B (a.f y r) v + r*a.B (a.f y r) (a.G y v) = a.B a.one v := by
  have t := a.solve y r i j v
  rw [a.change,a.fixed] at t
  exact t

theorem twice (y : R) (u v : E) : a.B u (a.G y (a.G y v)) = a.B v (a.G y (a.G y u)) := by
  rw [a.move,a.sym y (a.G y u),a.move y v]

theorem thrice (y : R) (u v : E) :
    a.B u (a.G y (a.G y (a.G y v))) = a.B v (a.G y (a.G y (a.G y u))) := by
  rw [a.move y u,a.twice y (a.G y u)]

/-- Resolvent identity with the test function G_y² 1. -/
theorem diff (i : Inside Y y) (k : Inside Y z) (j : 0 ≤ r) (l : 0 ≤ s) :
    let u := a.f z s
    let v := a.G y (a.G y (a.f y r))
    a.sec y r - a.B u (a.G y (a.Z y)) =
      s*a.B u (a.G z v)-r*a.B u (a.G y v) := by
  have left := a.weak k l (a.G y (a.G y (a.f y r)))
  have right := a.weak i j (a.G y (a.G y (a.f z s)))
  rw [a.twice y a.one] at left
  rw [a.twice y (a.f y r),a.thrice y (a.f y r),a.twice y a.one] at right
  simp only [sec,Z]
  grind

theorem relocate (y z s : R) :
    a.sec z s - a.B (a.f z s) (a.G y (a.Z y)) =
     (a.B (a.f z s) (a.G z (a.Z y))-a.B (a.f z s) (a.G y (a.Z y))) +
     (a.B (a.G z (a.f z s)) (a.G z a.one) - a.B (a.G z (a.f z s)) (a.G y a.one)) := by
  unfold sec
  rw [a.move z (a.f z s) (a.Z z),a.move z (a.f z s) (a.Z y)]
  unfold Z
  grind
end Arc
end Cr
