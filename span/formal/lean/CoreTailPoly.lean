import CoreTailContact
import CoreTilt

/-! Explicit characteristic polynomials of the two and three site rules.
No root approximation enters the argument. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.TinyRule
open ExpBound

def q₂ (w x : ℝ) : ℝ :=
  (2*w-1)*x^2 - 2*w*(8*w-5)*x + 2*w*(8*w^2-4*w-1)

def q₃ (w x : ℝ) : ℝ :=
  (32*w^3-48*w^2+24*w-5)*x^3 - 12*w*(48*w^3-80*w^2+44*w-9)*x^2 +
  12*w*(192*w^4-336*w^3+184*w^2-26*w-5)*x -
  24*w^2*(64*w^4-96*w^3+24*w^2+20*w-9)

variable {s : Finset ℝ} {p : ℝ → ℝ} {l w x : ℝ}

def test (s : Finset ℝ) (p Q : ℝ → ℝ) (j : ℕ) :=
  ∑ i ∈ s, p i * exp (-i*1) * i^j * Q i

theorem eval2 (j : ℕ) :
    test s p (q₂ w) j =
    (2*w-1)*moment s p (j+2) 1 - 2*w*(8*w-5)*moment s p (j+1) 1 +
    2*w*(8*w^2-4*w-1)*moment s p j 1 := by
  simp only [test, moment, mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold q₂
  rw [pow_add,pow_succ]
  ring

theorem eval3 (j : ℕ) :
    test s p (q₃ w) j =
    (32*w^3-48*w^2+24*w-5)*moment s p (j+3) 1 -
    12*w*(48*w^3-80*w^2+44*w-9)*moment s p (j+2) 1 +
    12*w*(192*w^4-336*w^3+184*w^2-26*w-5)*moment s p (j+1) 1 -
    24*w^2*(64*w^4-96*w^3+24*w^2+20*w-9)*moment s p j 1 := by
  simp only [test, moment, mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold q₃
  rw [pow_add i j 3,pow_add i j 2,pow_succ i j]
  ring

set_option maxHeartbeats 1000000

theorem orth2 (hl : 0 < l) (e : Van (miss l (F s p)) 1 3) (hw : w = 1-F s p 1) :
    test s p (q₂ w) 0 = 0 ∧ test s p (q₂ w) 1 = 0 := by
  constructor <;> rw [eval2] <;> norm_num only [Nat.reduceAdd] <;>
    simp only [mu0 hl e hw (by decide),mu1 hl e hw (by decide),mu2 hl e hw (by decide),
      mu3 hl e hw (by decide)] <;> ring

theorem orth3 (hl : 0 < l) (e : Van (miss l (F s p)) 1 5) (hw : w = 1-F s p 1) :
    test s p (q₃ w) 0 = 0 ∧ test s p (q₃ w) 1 = 0 ∧ test s p (q₃ w) 2 = 0 := by
  refine ⟨?_,?_,?_⟩ <;> rw [eval3] <;> norm_num only [Nat.reduceAdd] <;>
    simp only [mu0 hl e hw (by decide),mu1 hl e hw (by decide),mu2 hl e hw (by decide),
      mu3 hl e hw (by decide),mu4 hl e hw (by decide),mu5 hl e hw (by decide)] <;> ring

end ResetSpanCheck.TinyRule
