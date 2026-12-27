import GapPhase

/-!
Closed-form moments of the sine-tilted weight, expressed by their real
recursion. No integrability or quadrature-existence assertion is needed here.
-/

noncomputable section
open Real
namespace BrownianSpan

def coef (ν : ℝ) (n : ℕ) : ℝ := cos (arctan ν) ^ n * cos ((n:ℝ)*arctan ν)

def moment (ν : ℝ) (n : ℕ) : ℝ :=
  ν * cos (arctan ν) ^ (n+1) * sin (((n:ℝ)+1)*arctan ν)

private theorem tiltSin (ν : ℝ) : sin (arctan ν) = ν * cos (arctan ν) := by
  rw [sin_arctan, cos_arctan]
  ring

theorem tiltNorm (ν : ℝ) : (1+ν^2) * cos (arctan ν)^2 = 1 := by
  have h := sin_sq_add_cos_sq (arctan ν)
  rw [tiltSin] at h
  linarith only [h]

theorem tiltAmplitude (m : ℕ) : cos (arctan (tiltBound m)) ^ (2*m) = amplitude m := by
  have q := tiltNorm (tiltBound m)
  unfold amplitude
  rw [pow_mul]
  rw [eq_div_iff (by positivity), ←mul_pow, mul_comm, q, one_pow]

@[simp] theorem coefZero (ν : ℝ) : coef ν 0 = 1 := by simp [coef]

theorem coefDiff (ν : ℝ) (n : ℕ) : coef ν n - coef ν (n+1) = moment ν n := by
  let θ := arctan ν
  have h : cos ((n:ℝ)*θ) = cos (((n:ℝ)+1)*θ) * cos θ + sin (((n:ℝ)+1)*θ)*sin θ := by
    rw [←cos_sub, show ((n:ℝ)+1)*θ-θ = (n:ℝ)*θ by ring]
  dsimp [θ] at h
  rw [tiltSin] at h
  unfold coef moment
  rw [Nat.cast_succ,h,pow_succ]
  ring

theorem coefRec (ν : ℝ) (n : ℕ) :
    (1+ν^2)*coef ν (n+2) - 2*coef ν (n+1) + coef ν n = 0 := by
  let θ := arctan ν
  have h : cos (((n:ℝ)+2)*θ)+cos ((n:ℝ)*θ) = 2*cos (((n:ℝ)+1)*θ)*cos θ := by
    rw [show ((n:ℝ)+2)*θ=((n:ℝ)+1)*θ+θ by ring,
      show (n:ℝ)*θ=((n:ℝ)+1)*θ-θ by ring, cos_add, cos_sub]
    ring
  dsimp [θ] at h
  unfold coef
  push_cast
  rw [pow_add, pow_succ (cos (arctan ν)) n, ←mul_assoc,
    mul_left_comm (1+ν^2), tiltNorm, mul_one]
  linarith only [congrArg (fun z => cos (arctan ν)^n * z) h]

theorem initialRec {n : ℕ} (ν : ℝ) (h : 0 < n) :
    (1+ν^2)*(1-coef ν n) - 2*(1-coef ν (n-1)) + (1-coef ν (n-2)) = ν^2 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      norm_num [coef]
      linarith only [tiltNorm ν]
    | succ n =>
      simp only [Nat.add_sub_cancel, show n+1+1-2=n by omega]
      linarith only [coefRec ν n]

#print axioms initialRec
#print axioms coefDiff
end BrownianSpan
