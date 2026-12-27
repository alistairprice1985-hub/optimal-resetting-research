import HighClear
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {d p q α β u v : R}

structure Side (d r q u A a : R) : Prop where
  base : 0 ≤ a
  nn : 0 ≤ u
  small : u ≤ q
  pos : 0 ≤ A
  bound : d*A ≤ 20*r*q*a

theorem sideZero (hr : d ≤ r) (hd : 0 ≤ d)
    (h : Side d r p u A a) (l : Side d r q v B b) :
    d*(u*v) ≤ 36000*r*p*q*1 := by
  have m := Count.product h.nn l.nn h.small l.small
  have z := Count.product hd (mul_nonneg h.nn l.nn) (show d ≤ 36000*r by grind) m
  grind

theorem sideOne (hd : 0 ≤ d)
    (h : Side d r p u A a) (l : Side d r q v B b) :
    d*(A*v) ≤ 36000*r*p*q*a := by
  have m := Count.product (mul_nonneg hd h.pos) l.nn h.bound l.small
  have z := mul_nonneg hd (mul_nonneg h.pos l.nn)
  grind

theorem sideTwo (hd : 0 ≤ d) (ht : t ≤ 90*d)
    (h : Side d r p u A a) (l : Side d r q v B b) :
    d*(t*A*B) ≤ 36000*r*p*q*(r*a*b) := by
  have m := Count.product (mul_nonneg hd h.pos) (mul_nonneg hd l.pos) h.bound l.bound
  have z := mul_le_mul_of_nonneg_right ht (mul_nonneg hd (mul_nonneg h.pos l.pos))
  grind

theorem sideLift (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (g : u ≤ α*a) (e : d*v ≤ β*b) :
    d*(u*v) ≤ α*β*(a*b) := by
  have := Count.product hu (mul_nonneg hd hv) g e
  grind

theorem totalBudget {P S V W P₀ S₀ V₀ W₀ J : R}
    (hr : d ≤ r) (hd : 0 ≤ d) (ht : 0 ≤ t) (rad : t ≤ 90*d)
    (h : Side d r p u A a) (l : Side d r q v B b)
    (Pp : 0 ≤ P ∧ P ≤ α*P₀) (Sp : 0 ≤ S ∧ S ≤ α*S₀)
    (Vp : 0 ≤ V ∧ V ≤ α*V₀) (Wp : 0 ≤ W ∧ W ≤ α*W₀)
    (tri : J ≤ P*(u*v)+S*(A*v)+V*(B*u)+W*(t*A*B)) :
    d*J ≤ α*(36000*r*p*q)*(P₀+S₀*a+V₀*b+W₀*(r*a*b)) := by
  have hp := sideLift hd Pp.1 (mul_nonneg h.nn l.nn) Pp.2 (sideZero hr hd h l)
  have hs := sideLift hd Sp.1 (mul_nonneg h.pos l.nn) Sp.2 (sideOne hd h l)
  have hv := sideLift hd Vp.1 (mul_nonneg l.pos h.nn) Vp.2 (sideOne hd l h)
  have hw := sideLift hd Wp.1 (mul_nonneg (mul_nonneg ht h.pos) l.pos) Wp.2 (sideTwo hd rad h l)
  have := mul_le_mul_of_nonneg_left tri hd
  grind

#print axioms totalBudget

end High
