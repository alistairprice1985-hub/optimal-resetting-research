import GapIntegral

/-! Strict positivity of the parameter-one Laguerre form. -/
noncomputable section
open Polynomial Real Set MeasureTheory Filter
namespace BrownianSpan

theorem ordinaryPositive {P : ℝ[X]} (hp : P ≠ 0) : 0 < unweighted.w (P^2) := by
  classical
  let f := unweighted.integrand (X*P^2)
  have point (x : ℝ) : f x = exp (-x) * (x*(eval x P)^2) := by
    simp only [f,Kernel.integrand,unweighted,source,eval_mul,eval_X,eval_pow,one_mul]
  have hc : Continuous f := by
    have h₀ : Continuous (fun t : ℝ => eval t P) :=
      continuous_iff_continuousAt.mpr (fun t => (P.hasDerivAt t).continuousAt)
    rw [show f = fun x : ℝ => exp (-x)*(x*(eval x P)^2) from funext point]
    exact (continuous_exp.comp continuous_id.neg).mul (continuous_id.mul (h₀.pow 2))
  have pos : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    rw [point]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (le_of_lt hx) (sq_nonneg _))
  apply (setIntegral_pos_iff_support_of_nonneg_ae pos (unweighted.int _)).mpr
  have op : IsOpen (Function.support f ∩ Ioi 0) := by
    apply IsOpen.inter _ isOpen_Ioi
    exact isOpen_ne_fun hc continuous_const
  apply op.measure_pos volume
  obtain ⟨b,hb⟩ := P.roots.toFinset.bddAbove
  let x := max b 0 + 1
  have h₁ : b < x := by dsimp [x]; linarith [le_max_left b (0:ℝ)]
  have h₂ : 0 < x := by dsimp [x]; linarith [le_max_right b (0:ℝ)]
  have he : eval x P ≠ 0 := by
    intro h
    exact (not_le.mpr h₁) (hb (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)))
  have h₃ : 0 < f x := by rw [point]; positivity
  exact ⟨x,h₃.ne',h₂⟩

#print axioms ordinaryPositive
end BrownianSpan
