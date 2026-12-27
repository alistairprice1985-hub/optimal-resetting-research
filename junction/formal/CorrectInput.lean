import CorrectCalc
import CorrectSandwich
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Barrier
variable {a b h o e : Nat → R} {A : R}
theorem sandwichScaled {u v w t d : R} (p : 0<u) (x : 0≤v) (y : 0≤w)
    (j : 1≤(1+u*(v+w))*(1+u*t)) (k : (1+u*v)*((1+u*t)-u*d)≤1) :
    0-(v+w)≤t ∧ t≤ d+u*v^2-v := by
  have z := mul_nonneg (le_of_lt p) x
  have c : 0<1+u*(v+w) := by have := mul_nonneg (le_of_lt p) y;grind
  have i := mul_nonneg (le_of_lt p) (sq_nonneg (a:=v+w))
  have o := mul_nonneg (mul_nonneg x (le_of_lt p)) (mul_nonneg (le_of_lt p) (sq_nonneg (a:=v)))
  have := mul_nonneg (le_of_lt p) i
  have := mul_nonneg (le_of_lt p) o
  exact ⟨YLow.cancel c (YLow.cancel p (by grind)),YLow.cancel (show 0<1+u*v by grind)
    (YLow.cancel p (by grind))⟩

theorem limit (el : Lim e 0) (al : Lim a A) (bl : Lim b 0) (ol : Lim o 0)
    (p : ∀ i, 0<e i) (x : ∀ i, 0≤a i) (y : ∀ i, 0≤b i)
    (est : ∀ i, 1≤(1+e i*(a i+b i))*(1+e i*h i) ∧
      (1+e i*a i)*((1+e i*h i)-e i*o i)≤1) : Lim h (-A) := by
  have l := (Lim.const 0).sub (al.add bl)
  have v := (ol.add (el.mul al.sq)).sub al
  exact (l.congr (fun _ => rfl) (by grind)).sandwich
    (v.congr (fun _ => rfl) (by grind)) (Late.all fun i =>
      sandwichScaled (p i) (x i) (y i) (est i).1 (est i).2)
#print axioms limit
end Barrier
end Correct
