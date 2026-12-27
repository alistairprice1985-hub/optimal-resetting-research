import InverseArm
import InverseArmSquare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
variable {J : R → Jet R} {c e H : R}

theorem chord (hc : CompleteUnit R) (d : D f g) (ap : 0 ≤ a) (ab : a < b) :
    ∃ x, a < x ∧ x < b ∧ (b-a)*g x=f b-f a := by
  have j := ((D.const (b-a)).mul (d.sub (D.const (f a)))).sub
    ((D.const (f b-f a)).mul (D.id.sub (D.const a)))
  obtain ⟨x,l,u,k⟩ := j.rolle hc ap ab (by grind)
  exact ⟨x,l,u,by grind⟩

theorem monotone (hc : CompleteUnit R) (d : D f g) (ap : 0 ≤ a) (ab : a ≤ b)
    (p : ∀ x, a < x → x < b → 0 ≤ g x) : f a ≤ f b := by
  by_cases z : a=b
  · rw [z]; exact le_refl _
  obtain ⟨x,l,u,k⟩ := chord hc d ap (show a<b by grind)
  have := mul_nonneg (show 0 ≤ b-a by grind) (p x l u); grind

/-- J majorizes the reciprocal D=Z through b, touching at a and b.
Both contacts are local minima of J−Z on the rate half-line. -/
structure Contacts (J Z : R → Jet R) (a b : R) : Prop where
  j : Curve J
  d : Curve Z
  lo : 0 ≤ a
  lt : a < b
  major : ∀ x, 0 ≤ x → x ≤ b → (Z x).v ≤ (J x).v
  meet : (Z b).v = (J b).v
  meet0 : (Z a).v = (J a).v
  first : Well (fun x => (J x).v-(Z x).v) a
  last : Well (fun x => (J x).v-(Z x).v) b

namespace Contacts
variable (m : Contacts J Z a b)
include m

theorem slopes : (Z a).d ≤ (J a).d ∧ (J b).d=(Z b).d := by
  have d := m.j.diff.sub m.d.diff
  have u := (d.well m.first).1
  have v := (d.well m.last).2 (lt_of_le_of_lt m.lo m.lt)
  grind

theorem negative (hc : CompleteUnit R) :
    ∃ x, a<x ∧ x<b ∧ (J x).dd ≤ (Z x).dd := by
  obtain ⟨x,p,q,v⟩ := chord hc (m.j.twice.sub m.d.twice) m.lo m.lt
  have h := m.slopes
  have ap := m.lt
  exact ⟨x,p,q,(mul_le_mul_iff_of_pos_left (show 0 < b-a by grind)).mp (by grind)⟩

theorem locate (hc : CompleteUnit R) (c e : R)
    (h : ∀ x, a<x → x<b → 2*c*x-e ≤ (J x).dd-(Z x).dd) :
    c*(a+b) ≤ e := by
  have d := (m.j.twice.sub m.d.twice).sub
    (((D.const c).mul (D.id.mul D.id)).sub ((D.const e).mul D.id))
  have j := monotone hc d m.lo (le_of_lt m.lt) (by
    intro x p q; have := h x p q; grind)
  have g := m.slopes
  have := m.lt
  apply (mul_le_mul_iff_of_pos_left (show 0 < b-a by grind)).mp; grind

theorem interceptBound (hc : CompleteUnit R) (sp : 0 ≤ s) (ss : s ≤ b) (ep : 0 ≤ e)
    (h : ∀ x, 0 < x → x < b → -e ≤ (J x).dd ∧ (Z x).dd ≤ 0) :
    inertia Z s ≤ (J 0).v+s*(e*b) := by
  have d := monotone hc ((D.const 0).sub m.d.twice) sp ss
    (by intro x l u; have := (h x (by grind) u).2; grind)
  have k := m.slopes
  have q := m.major s sp ss
  have g : (J s).v ≤ (J 0).v+s*((J b).d+e*b) := by
    by_cases z : 0 < s
    · obtain ⟨x,p,l,v⟩ := chord hc m.j.diff (le_refl _) z
      have u := monotone hc (m.j.twice.add ((D.const e).mul D.id)) (le_of_lt p)
        (show x≤b by grind) (by intro y yl yu; have := (h y (by grind) yu).1; grind)
      have := mul_nonneg ep (le_of_lt p)
      have := mul_le_mul_of_nonneg_left (show (J x).d ≤ (J b).d+e*b by grind) sp
      grind
    rw [show s=0 by grind]; grind
  have := mul_le_mul_of_nonneg_left (show (J b).d ≤ (Z s).d by grind) sp
  unfold inertia; grind

theorem compare (hc : CompleteUnit R) (sp : 0 < s) (ss : s < t) (bb : b=t*t)
    (h : ∀ x, s ≤ x → x < t → w*x ≤ 2*inertia Z (x*x)) :
    ((J b).v-w*t)*(s*s) ≤ ((J (s*s)).v-w*s)*b := by
  have z := secant hc m.d sp ss h
  have k := m.meet
  have u := m.major (s*s) (le_of_lt (mul_pos sp sp))
    (by have := mul_pos (show 0 < t-s by grind) (show 0 < t+s by grind); grind)
  have := mul_le_mul_of_nonneg_right u (le_of_lt (lt_of_le_of_lt m.lo m.lt))
  rw [bb] at *; grind

end Contacts
#print axioms Contacts.compare
#print axioms Contacts.interceptBound
#print axioms Contacts.locate
end InverseArm
