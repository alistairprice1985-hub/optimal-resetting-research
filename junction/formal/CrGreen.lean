import Coexist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}

/-- Symmetric positive forms on a common test space. No spectral or
regularity assumptions appear in this algebraic part. -/
structure Form (R E : Type) [Field R] [LE R] where
  B : E → E → R
  G : E → E
  one : E
  sum : E → E → E
  scale : R → E → E
  add : ∀ v w z, B (sum v w) z = B v z + B w z
  mult : ∀ c v z, B (scale c v) z = c * B v z
  symmetric : ∀ v w, B v w = B w v
  selfadjoint : ∀ v w, B v (G w) = B w (G v)
  pos : ∀ v, 0 ≤ B v v
  semipos : ∀ v, 0 ≤ B v (G v)

namespace Form
variable (a : Form R E) {f : E}

def Satisfies (r : R) (f : E) :=
  ∀ v, a.B f v+r*a.B f (a.G v)=a.B a.one v

def form (r : R) (v w : E) := a.B v w + r*a.B v (a.G w)

theorem sym (r : R) (v w : E) : a.form r v w = a.form r w v := by
  unfold form
  rw [a.symmetric v w,a.selfadjoint v w]

theorem lin (r t : R) (v w z : E) : a.form r (a.sum (a.scale t v) w) z =
    t*a.form r v z + a.form r w z := by
  simp only [form,a.add,a.mult]
  grind

theorem square (r t : R) (hr : 0 ≤ r) (v w : E) :
    0 ≤ t^2*a.form r v v + 2*t*a.form r v w + a.form r w w := by
  let u := a.sum (a.scale t v) w
  have nn : 0 ≤ a.form r u u := by
    have := a.pos u
    have := mul_nonneg hr (a.semipos u)
    unfold form
    grind
  unfold u at nn
  rw [a.lin,a.sym r v,a.sym r w,a.lin,a.lin,a.sym r w v] at nn
  grind

theorem bound (hr : 0 ≤ r) (eq : a.Satisfies r f)
    (mass : a.B a.one a.one = m) : a.B f a.one ≤ m := by
  have nn := a.square 0 (-1) (le_refl _) f a.one
  have u := eq f
  rw [a.symmetric a.one f] at u
  have := mul_nonneg hr (a.semipos f)
  unfold form at nn
  grind

theorem lower (hr : 0 ≤ r) (eq : a.Satisfies r f)
    (mass : a.B a.one a.one = m) (first : a.B a.one (a.G a.one) = m*p)
    (hp : 0 ≤ p) : m ≤ (1+r*p)*a.B f a.one := by
  let t := 1+r*p
  have tp : 0 < t := by have := mul_nonneg hr hp; unfold t; grind
  have nn := a.square r (-t) hr f a.one
  have v : a.form r f f = a.B f a.one := (eq f).trans (a.symmetric _ _)
  have w : a.form r f a.one = m := (eq _).trans mass
  have b : a.form r a.one a.one = m*t := by rw [form,first,mass]; unfold t; grind
  rw [v,w,b] at nn
  apply (mul_le_mul_iff_of_pos_left tp).mp
  change t*m ≤ t*(t*a.B f a.one)
  grind

/-- Exact remainder, avoiding differentiation under a spectral integral. -/
theorem expansion (eq : a.Satisfies r f)
    (mass : a.B a.one a.one = m) (first : a.B a.one (a.G a.one) = m*p) :
    a.B f a.one = m+r*(-m*p+r*a.B f (a.G (a.G a.one))) := by
  have v := eq a.one
  have w := eq (a.G a.one)
  rw [mass] at v
  rw [first] at w
  have := congrArg (r * ·) w
  grind

theorem second (eq : a.Satisfies 0 f) :
    a.B f (a.G (a.G a.one)) = a.B (a.G a.one) (a.G a.one) := by
  have t := eq (a.G (a.G a.one))
  rw [a.selfadjoint a.one (a.G a.one)] at t
  grind

end Form

theorem tests (hr : 0 ≤ r) (hm : 0 < m) (hp : 0 ≤ p)
    (lower : m ≤ (1+r*p)*u) (upper : u ≤ m) : Stieltjes m p r u := by
  intro A B C hyp
  have g := hyp p hp
  by_cases n : 0 ≤ C
  · have i := mul_le_mul_of_nonneg_right g (le_of_lt hm)
    have j := mul_le_mul_of_nonneg_left lower n
    have l : 0 < 1+r*p := by have := mul_nonneg hr hp; grind
    apply (mul_le_mul_iff_of_pos_right l).mp
    grind
  have a : A ≤ C := by have := hyp 0 (le_refl _); grind
  have b : B ≤ 0 := by
    by_cases pos : 0 < B
    · have d := hyp ((-A)*B⁻¹) (mul_nonneg (by grind) (le_of_lt (inv_pos_iff.mpr pos)))
      have i := Field.mul_inv_cancel (show B ≠ 0 by grind)
      have j := congrArg ((-A)* ·) i
      rw [show A+B*(-A*B⁻¹)=0 by grind] at d
      grind
    grind
  have i := mul_nonpos_of_nonpos_of_nonneg b hp
  have := mul_le_mul_of_nonneg_right (show A+B*p ≤ C by grind) (le_of_lt hm)
  exact le_trans this (mul_le_mul_of_nonpos_left upper (by grind))

#print axioms Form.lower
#print axioms Form.expansion
#print axioms tests
end Cr
