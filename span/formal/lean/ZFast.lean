import ZStationary

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

variable {s : Finset ℝ} {p : ℝ → ℝ} {l w B : ℝ}

theorem fast3 (hl : 0 < l) (e : Van (miss l (F s p)) 1 3) (hw : w = 1-F s p 1) :
    moment s p 1 1 = (2*w) * F s p 1 ∧
    moment s p 2 1 = (8*w^2 - 2*w)*F s p 1 ∧
    moment s p 3 1 = (48*w^3 - 24*w^2)*F s p 1 := by
  have z := e.base
  unfold miss at z
  have p0 : w * (l+1) = 1 := by rw [hw]; linarith only [z]
  have m1 : moment s p 1 1 = (2*w)*F s p 1 := by
    have h := stationEq hl (show Van (miss l (F s p)) 1 1 by
      intro k hk; exact e k (by omega))
    rw [one_mul, ← hw] at h
    exact h
  have m2 : moment s p 2 1 = (8*w^2-2*w)*F s p 1 := by
    have h := e 2 (by decide)
    simp only [iteratedDeriv_succ,iteratedDeriv_zero, miss_second, one_pow] at h
    rw [m1] at h
    calc
      _ = w * ((l+1)*moment s p 2 1) := by rw [← mul_assoc,p0,one_mul]
      _ = _ := by linarith only [congrArg (fun q : ℝ => w*q) h]
  refine ⟨m1,m2,?_⟩
  have h := e 3 (by decide)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero, miss_third, one_pow] at h
  rw [m1,m2] at h
  calc
    _ = w * ((l+1)*moment s p 3 1) := by rw [← mul_assoc,p0,one_mul]
    _ = _ := by linarith only [congrArg (fun q : ℝ => w*q) h]

theorem smallCubic (h : 3/4 < w) (g : w < 1) :
    16*w^3 - (708/25)*w^2 + (69629/5000)*w - 16129/10000 < 0 := by
  have p := mul_pos (mul_pos (by linarith : 0 < w-3/4)
    (by linarith : 0 < 1-w)) (show 0 < 16*w - 8/25 by linarith)
  linarith only [p,g,h]

end ResetSpanCheck
