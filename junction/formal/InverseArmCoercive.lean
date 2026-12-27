import InverseArmGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
variable {J : R → Jet R} {e : R}

theorem OnArm.increasing (p : OnArm l β Z K b) (hc : CompleteUnit R) (c : Curve Z)
    (ap : 0 ≤ a) (ab : a < b) : inertia Z a < inertia Z b := by
  have h := c.diff.sub (D.id.mul c.twice)
  obtain ⟨x,xl,xu,k⟩ := chord hc h ap ab
  have xp := lt_of_le_of_lt ap xl
  obtain ⟨_,_,v⟩ := p x (le_of_lt xp) (le_of_lt xu)
  have := mul_pos (show 0 < b-a by grind)
    (mul_pos xp (show 0 < -(Z x).dd by have := v.strict hc c xp; grind))
  unfold inertia; grind

/-- An explicit necessary inequality excluding coalescence on very small scales. -/
theorem Contacts.coercive (m : Contacts J Z a b) (hc : CompleteUnit R) (p : OnArm l β Z K b)
    (ep : 0 ≤ e) (j : ∀ x, 0 < x → x < b → -e ≤ (J x).dd) :
    1 ≤ 2112*e*K^2*((J 0).v+e*b^2)^3 := by
  have bp := lt_of_le_of_lt m.lo m.lt
  obtain ⟨x,xl,xu,d⟩ := m.negative hc
  have xp := lt_of_le_of_lt m.lo xl
  obtain ⟨_,_,v⟩ := p x (le_of_lt xp) (le_of_lt xu)
  have y := m.interceptBound hc (le_of_lt bp) (le_refl _) ep (by
    intro r rl ru
    obtain ⟨_,_,w⟩ := p r (le_of_lt rl) (le_of_lt ru)
    exact ⟨j _ rl ru,le_of_lt (w.strict hc m.d rl)⟩)
  have bound := lt_of_lt_of_le (p.increasing hc m.d (le_of_lt xp) xu) y
  have ip := (v.intercept m.d).1
  have i := le_of_lt ip
  have cu := cubeMonotone i (show inertia Z x ≤ (J 0).v+e*b^2 by grind)
  have u := mul_le_mul_of_nonneg_left cu (mul_nonneg ep (sq_nonneg (a:=K)))
  have q : 0 ≤ (inertia Z x)^3 := by have := mul_nonneg i (mul_nonneg i i); grind
  have := mul_le_mul_of_nonneg_right (show -(Z x).dd ≤ e by have := j _ xp xu; grind)
    (mul_nonneg (sq_nonneg (a:=K)) q)
  have := v.curvature hc m.d xp
  grind

#print axioms OnArm.increasing
#print axioms Contacts.coercive
end InverseArm
