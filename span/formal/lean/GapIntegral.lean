import GapExtreme
import GapSinc
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrals on the positive half-line against a bounded kernel and the ordinary
Laguerre measure. The polynomial integrability statements are unconditional. -/
noncomputable section
open Real Polynomial MeasureTheory Set Filter Topology
namespace BrownianSpan

structure Kernel where
  f : ℝ → ℝ
  cont : Continuous f
  bound : ∀ t, |f t| ≤ 1

def unweighted : Kernel := ⟨fun _ => 1, continuous_const, by simp⟩

def sincWeight (ν : ℝ) : Kernel :=
  ⟨fun t => sinc (ν*t), continuous_sinc.comp (continuous_const.mul continuous_id),
    fun _ => abs_sinc_le_one _⟩

def source (p : ℝ[X]) (x : ℝ) : ℝ := exp (-x) * eval x p

theorem sourceInt (p : ℝ[X]) : IntegrableOn (source p) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : source (p+q) = fun x => source p x + source q x := by
      ext1 x
      simp [source,mul_add]
    rw [e]
    exact hp.add hq
  | monomial n a =>
    have h := Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
    simp only [add_sub_cancel_right, rpow_natCast] at h
    have e : source (monomial n a) = fun x : ℝ => a*(exp (-x)*x^n) := by
      ext1 x
      simp only [source, eval_monomial]
      ring
    rw [e]
    exact h.const_mul a

theorem sourceZero (p : ℝ[X]) : Tendsto (source p) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr (fun x => ?_)
    simp only [source,eval_add,mul_add]
  | monomial n a =>
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    simp only [source,eval_monomial]
    ring


theorem sourceDerivative (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (source p) (source (derivative p - p) t) t := by
  convert (hasDerivAt_id' t).neg.exp.mul (p.hasDerivAt t) using 1
  simp only [source, eval_sub, Pi.neg_apply]
  ring

namespace Kernel

def integrand (k : Kernel) (p : ℝ[X]) (t : ℝ) : ℝ := k.f t * source p t

theorem int (k : Kernel) (p : ℝ[X]) :
    IntegrableOn (k.integrand p) (Ioi 0) :=
  Integrable.bdd_mul (sourceInt p) k.cont.aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [norm_eq_abs] using k.bound t))

def raw (k : Kernel) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in Ioi 0, k.integrand p t
  map_add' p q := by
    have h : k.integrand (p+q) = fun t => k.integrand p t + k.integrand q t := by
      ext1 t
      simp only [integrand, source, eval_add, mul_add]
    rw [h]
    exact integral_add (k.int p) (k.int q)
  map_smul' c p := by
    have h : k.integrand (c • p) = fun t => c * k.integrand p t := by
      ext1 t
      simp only [integrand, source, smul_eq_C_mul,eval_C_mul]
      ring
    rw [h]
    exact integral_const_mul c _

def w (k : Kernel) : ℝ[X] →ₗ[ℝ] ℝ :=
  k.raw.comp (LinearMap.mul ℝ ℝ[X] X)

theorem w_eq (k : Kernel) (p : ℝ[X]) : k.w p = k.raw (X*p) := rfl

theorem raw_le {k l : Kernel} {p q : ℝ[X]}
    (h : ∀ t : ℝ, 0 < t → eval t p * k.f t ≤ eval t q * l.f t) :
    k.raw p ≤ l.raw q := by
  apply setIntegral_mono_on (k.int p) (l.int q) measurableSet_Ioi
  intro t ht
  dsimp only [integrand,source]
  linarith only [mul_le_mul_of_nonneg_left (h t ht) (exp_pos (-t)).le]

theorem w_le {k l : Kernel} {p q : ℝ[X]}
    (h : ∀ t : ℝ, 0 < t → eval t p * k.f t ≤ eval t q * l.f t) :
    k.w p ≤ l.w q := by
  rw [w_eq,w_eq]
  apply raw_le
  intro t ht
  rw [eval_mul,eval_mul,eval_X,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) ht.le

theorem w_C_mul (k : Kernel) (p : ℝ[X]) (a : ℝ) :
    k.w (C a*p) = a * k.w p := by
  rw [←smul_eq_C_mul, map_smul, smul_eq_mul]

theorem w_sq (p : ℝ[X]) : 0 ≤ unweighted.w (p^2) := by
  rw [← map_zero unweighted.w]
  apply w_le
  intro t _
  simp only [eval_zero,eval_pow,unweighted]
  simp only [mul_one]
  exact sq_nonneg _
end Kernel

theorem rawDerivative (p : ℝ[X]) :
    unweighted.raw (derivative p - p) = -eval 0 p := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici (0:ℝ)) => sourceDerivative p x)
    (sourceInt (derivative p - p)) (sourceZero p)
  change (∫ x in Ioi 0, unweighted.integrand (derivative p - p) x) = _
  simp only [Kernel.integrand, unweighted, one_mul]
  simpa only [source, neg_zero, exp_zero, one_mul, zero_sub] using h

#print axioms Kernel.w_le
#print axioms rawDerivative
end BrownianSpan
