import InverseArmContact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
variable {J : R → Jet R} {C h σ γ : R}

def OnArm (l : Integral R n) (β : R → R) (Z : R → Jet R) (K b : R) :=
  ∀ r, 0 ≤ r → r ≤ b → ∃ g q, Data l β g q Z K r

theorem cubeMonotone (a0 : 0 ≤ a) (ab : a ≤ b) : a^3 ≤ b^3 := by
  have b0 := le_trans a0 ab
  have := mul_le_mul_of_nonneg_left ab (mul_nonneg a0 a0)
  have := mul_le_mul_of_nonneg_left ab (mul_nonneg a0 b0)
  have := mul_le_mul_of_nonneg_left ab (mul_nonneg b0 b0)
  grind

theorem smallScale (kp : 0 < K) (sp : 0 < σ) (eq : K*σ^2=1)
    (cp : 1 ≤ C) (hp : 0 < h) (ip : 0 < I) (bd : I ≤ 2*C*h*σ)
    (u : 1 ≤ 2112*(-x)*K^2*I^3) (j : -C*h^2 ≤ x) :
    σ ≤ 16896*C^4*h^5 := by
  have i3 : 0 < I^3 := by have := mul_pos ip (mul_pos ip ip); grind
  have k2 : 0 < K^2 := by have := mul_pos kp kp; grind
  have q : 0 < C*h^2 := by have := mul_pos (show 0<C by grind) (mul_pos hp hp); grind
  have y := mul_le_mul_of_nonneg_right (show -x ≤ C*h^2 by grind) (le_of_lt (mul_pos k2 i3))
  have z := mul_le_mul_of_nonneg_left (cubeMonotone (le_of_lt ip) bd) (le_of_lt (mul_pos q k2))
  have i : 1 ≤ 2112*(C*h^2)*K^2*(2*C*h*σ)^3 := by grind
  have := mul_le_mul_of_nonneg_right i (le_of_lt sp)
  have := congrArg (fun a => 16896*C^4*h^5*a^2) eq
  grind

namespace Contacts
variable (m : Contacts J Z a b)
include m

theorem secantCompare (hc : CompleteUnit R) (p : OnArm l β Z K b)
    (sp : 0 < s) (ss : s < t) (bt : b=t*t) (vp : 0 < σ) (e : K*σ^2=1) :
    ((J b).v-σ*t)*(s*s) ≤ ((J (s*s)).v-σ*s)*b := by
  apply m.compare hc sp ss bt
  intro x xl xu
  have xp := lt_of_lt_of_le sp xl
  have j : x*x ≤ b := by
    have := mul_pos (show 0<t-x by grind) (show 0<t+x by grind); grind
  obtain ⟨_,_,h⟩ := p (x*x) (le_of_lt (mul_pos xp xp)) j
  exact (h.intercept m.d).2.2 _ (le_of_lt (mul_pos vp xp)) (by have := congrArg (·*(x*x)) e; grind)

/-- Contact obstruction under only finite comparator estimates.
σ=1/√K, h is the short-arm excess. The assumptions on J are the
initial-value and affine curvature inequalities after choosing constants. -/
theorem gap (hc : CompleteUnit R) (p : OnArm l β Z K b) (sp : 0 < σ) (eq : K*σ^2=1)
    (cp : 1 ≤ C) (hp : 0 < h) (hu : h ≤ 1)
    (at0 : (J 0).v ≤ C*h*σ)
    (bl : b ≤ C*h)
    (j1 : ∀ x, 0 < x → x < b → -(C*h^2) ≤ (J x).dd) :
    σ ≤ 16896*C^4*h^4 := by
  have cn : 0 < C := by grind
  have zp : 0 < b := lt_of_le_of_lt m.lo m.lt
  have h2 : 0 < h^2 := by have := mul_pos hp hp; grind
  have c2 : 0 < C^2 := by have := mul_pos cn cn; grind
  have c3 : 0 < C^3 := by have := mul_pos cn c2; grind
  have h4 : 0 < h^4 := by have := mul_pos h2 h2; grind
  have c4 : 0 < C^4 := by have := mul_pos c2 c2; grind
  have dd (x : R) (l : 0 < x) (u : x < b) : (Z x).dd < 0 := by
    obtain ⟨_,_,h⟩ := p x (le_of_lt l) (le_of_lt u)
    exact h.strict hc m.d l
  let t := 4*C*h
  have tp : 0 < t := by have := mul_pos cn hp; unfold t; grind
  have ub (x : R) (l : 0 ≤ x) (u : x ≤ b) (xt : x ≤ t*t) :
      inertia Z x ≤ C*h*σ+16*C^4*h^5 := by
    have v := m.interceptBound hc l u (le_of_lt (mul_pos cn h2))
      (fun y yl yu => ⟨j1 y yl yu,le_of_lt (dd y yl yu)⟩)
    have := mul_le_mul_of_nonneg_right xt (le_of_lt (mul_pos (mul_pos cn h2) zp))
    have := mul_le_mul_of_nonneg_left bl (le_of_lt (mul_pos (mul_pos tp tp) (mul_pos cn h2)))
    unfold t at *; grind
  by_cases big : σ ≤ 16*C^3*h^4
  · have := mul_le_mul_of_nonneg_right cp (le_of_lt (mul_pos c3 h4))
    have := mul_pos c3 h4
    grind
  have small : b < t*t := by
    by_cases h1 : t*t ≤ b
    · have j := ub (t*t) (le_of_lt (mul_pos tp tp)) h1 (le_refl _)
      obtain ⟨_,_,k⟩ := p _ (le_of_lt (mul_pos tp tp)) h1
      have w := (k.intercept m.d).2.2 (σ*t) (le_of_lt (mul_pos sp tp))
        (by have := congrArg (·*(t*t)) eq; grind)
      have := mul_lt_mul_of_pos_left (show 16*C^3*h^4 < σ by grind) (mul_pos cn hp)
      unfold t at *; grind
    grind
  obtain ⟨x,l,u,z⟩ := m.negative hc
  have xp := lt_of_le_of_lt m.lo l
  obtain ⟨_,_,k⟩ := p x (le_of_lt xp) (le_of_lt u)
  have bd := ub x (le_of_lt xp) (le_of_lt u) (by grind)
  have := mul_lt_mul_of_pos_left (show 16*C^3*h^4 < σ by grind) (mul_pos cn hp)
  have e := smallScale k.cap sp eq cp hp (k.intercept m.d).1 (by grind)
    (k.curvature hc m.d xp) (by have := j1 x xp u; grind)
  have := mul_le_mul_of_nonneg_left hu (le_of_lt (mul_pos c4 h4))
  grind

end Contacts
#print axioms Contacts.gap
#print axioms Contacts.secantCompare
end InverseArm
