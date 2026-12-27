import Green
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Green
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type} {r s t h u v w m L K : R}

namespace Arm
variable (p : Arm V R)

theorem boundedF (hr : 0 ≤ r) : p.B (p.f r) (p.f r) ≤ p.C*p.mass := by
  have a := p.a.quad (p.f 0) (p.f r) 1 (-1)
  have n := mul_nonneg hr (p.b.nonneg (p.f r))
  have b := p.base r hr (p.f r)
  have d : p.A (p.f r) (p.f r) ≤ p.A (p.f 0) (p.f 0) := by grind
  exact le_trans (p.op _) (mul_le_mul_of_nonneg_left d p.c)

theorem boundedG (hr : 0 ≤ r) : p.B (p.g r) (p.g r) ≤ p.C^2*(p.C*p.mass) := by
  have a := p.b.quad (p.f r) (p.g r) p.C (-1)
  have n := mul_nonneg hr (p.b.nonneg (p.g r))
  have b := p.next r hr (p.g r)
  have c := p.op (p.g r)
  have e := mul_le_mul_of_nonneg_left
    (show p.A (p.g r) (p.g r) ≤ p.B (p.f r) (p.g r) by grind) p.c
  have d := mul_le_mul_of_nonneg_left (p.boundedF hr) (sq_nonneg (a:=p.C))
  grind

def M (r : R) := p.C*p.mass+p.B (p.g r) (p.g r)
def N (r : R) := 2*(p.C*p.mass+p.B (p.j r) (p.j r))+
  (p.C^2*(p.C*p.mass)+p.B (p.g r) (p.g r))

theorem mn : 0 ≤ p.C*p.mass := mul_nonneg p.c (p.a.nonneg _)

theorem m0 (r : R) : 0 ≤ p.M r := by
  have := p.mn
  have := p.b.nonneg (p.g r)
  unfold M
  grind

theorem n0 (r : R) : 0 ≤ p.N r := by
  have := p.mn
  have := mul_nonneg (sq_nonneg (a:=p.C)) p.mn
  have := p.b.nonneg (p.g r)
  have := p.b.nonneg (p.j r)
  unfold N
  grind

theorem bound1 (hs : 0 ≤ s) (r : R) :
    -p.M r ≤ p.B (p.f s) (p.g r) ∧ p.B (p.f s) (p.g r) ≤ p.M r := by
  have := p.b.abs (p.f s) (p.g r)
  have := p.boundedF hs
  unfold M
  grind

theorem bound2 (hs : 0 ≤ s) (r : R) :
    -p.N r ≤ 2*p.B (p.f s) (p.j r)+p.B (p.g s) (p.g r) ∧
    2*p.B (p.f s) (p.j r)+p.B (p.g s) (p.g r) ≤ p.N r := by
  have := p.b.abs (p.f s) (p.j r)
  have := p.b.abs (p.g s) (p.g r)
  have := p.boundedF hs
  have := p.boundedG hs
  unfold N
  grind

#print axioms bound1
#print axioms bound2
end Arm
end Short.Green
