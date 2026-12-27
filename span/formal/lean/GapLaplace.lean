import GapIntegral
import GapMoments

/-!
The factorial-normalized sine moments from integration by parts. A phase
displacement by arctan ν absorbs the differentiation of the exponential.
-/

noncomputable section
open Real Polynomial MeasureTheory Set Filter Topology
namespace BrownianSpan

def sine (ν φ : ℝ) : Kernel :=
  ⟨fun t => sin (ν*t+φ), continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const),
    fun _ => abs_sin_le_one _⟩

private theorem kernelTail (k : Kernel) (p : ℝ[X]) :
    Tendsto (k.integrand p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp (sourceZero p)) (fun _ => norm_nonneg _) ?_
  intro x
  change ‖k.f x * source p x‖ ≤ ‖source p x‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa only [norm_eq_abs] using k.bound x)

private theorem sineIdentity (ν φ : ℝ) :
    sin φ = cos (arctan ν) * (sin (φ+arctan ν) - ν*cos (φ+arctan ν)) := by
  have h : sin (arctan ν) = ν*cos (arctan ν) := by rw [sin_arctan,cos_arctan]; ring
  calc
    sin φ = sin (φ+arctan ν-arctan ν) := by rw [add_sub_cancel_right]
    _ = _ := by rw [sin_sub,h]; ring

private theorem sineDerivative (ν φ : ℝ) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => -cos (arctan ν) * (sine ν (φ+arctan ν)).integrand p t)
      ((sine ν φ).integrand p x -
        cos (arctan ν) * (sine ν (φ+arctan ν)).integrand (derivative p) x) x := by
  let θ := arctan ν
  have h := ((((hasDerivAt_id' x).const_mul ν).add_const (φ+θ)).sin.mul
    (sourceDerivative p x)).const_mul (-cos θ)
  convert h using 1
  simp only [Kernel.integrand, sine, source, θ,eval_sub]
  rw [sineIdentity ν (ν*x+φ), add_assoc]
  ring

theorem sineStep (ν φ : ℝ) (p : ℝ[X]) :
    (sine ν φ).raw p = cos (arctan ν) *
      (sin (φ+arctan ν) * eval 0 p + (sine ν (φ+arctan ν)).raw (derivative p)) := by
  have int₁ := (sine ν φ).int p
  have int₂ := (sine ν (φ+arctan ν)).int (derivative p)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ))
    (fun x _ => sineDerivative ν φ p x)
    (int₁.sub (int₂.const_mul (cos (arctan ν))))
    ((kernelTail _ _).const_mul _)
  rw [integral_sub int₁ (int₂.const_mul _), integral_const_mul] at h
  change (sine ν φ).raw p - cos (arctan ν) * (sine ν (φ+arctan ν)).raw (derivative p) =
    -cos (arctan ν) * 0 - -cos (arctan ν) * (sine ν (φ+arctan ν)).integrand p 0 at h
  have e : (sine ν (φ+arctan ν)).integrand p 0 = sin (φ+arctan ν) * eval 0 p :=
    by simp [Kernel.integrand, sine, source]
  rw [e] at h
  linarith

theorem sinePower (ν φ : ℝ) (n : ℕ) :
    (sine ν φ).raw (X^n) = (n.factorial:ℝ) * cos (arctan ν)^(n+1) *
      sin (φ+((n:ℝ)+1)*arctan ν) := by
  induction n generalizing φ with
  | zero => rw [sineStep]; simp
  | succ n ih =>
    rw [sineStep, derivative_X_pow, eval_pow, eval_X,zero_pow (Nat.succ_ne_zero n),
      Nat.add_sub_cancel, ←smul_eq_C_mul, map_smul, smul_eq_mul, ih, Nat.factorial_succ]
    push_cast
    rw [show φ+arctan ν+((n:ℝ)+1)*arctan ν=φ+((n:ℝ)+1+1)*arctan ν by ring]
    ring

theorem sineMoment (ν : ℝ) (n : ℕ) :
    ν^2 * (sincWeight ν).w (X^n) = (n.factorial:ℝ) * moment ν n := by
  by_cases h : ν = 0
  · simp [h,moment]
  have eq : (fun x => ν^2 * (sincWeight ν).integrand (X*X^n) x) =
      fun x => ν * (sine ν 0).integrand (X^n) x := by
    ext1 x
    by_cases hx : x = 0
    · simp [Kernel.integrand,source,sincWeight,sine,hx]
    simp only [Kernel.integrand,source,sincWeight,sine,eval_mul,eval_X,add_zero,
      sinc_of_ne_zero (mul_ne_zero h hx)]
    field_simp
  have integralEq := congrArg (fun f : ℝ → ℝ => ∫ t in Ioi 0, f t) eq
  dsimp only at integralEq
  rw [integral_const_mul,integral_const_mul] at integralEq
  change ν^2 * (sincWeight ν).w (X^n) = ν * (sine ν 0).raw (X^n) at integralEq
  rw [integralEq,sinePower,zero_add,moment]
  ring

#print axioms sineMoment
end BrownianSpan
