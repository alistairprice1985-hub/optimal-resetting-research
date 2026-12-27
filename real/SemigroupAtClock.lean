import SemigroupRenewal
import SemigroupDiffusion
import Mathlib.Probability.Distributions.Exponential

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology ProbabilityTheory
open scoped Classical
variable {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
variable {π:Measure Ω} [IsProbabilityMeasure π] {ν:Measure Λ} [IsProbabilityMeasure ν]
variable {Z:ℝ→Ω→X} {Y:ℝ→Λ→X} {τ:Ω→ℝ} {σ:Λ→ℝ}
variable {K H:ℝ→Kernel X X} {Q R:ℝ→(X→ℝ)→X→ℝ} {q:ℝ→X→ℝ}
variable {r b s t u v z:ℝ} {a o x:X} {G:Finset ℝ} {F:Records X→ℝ}
variable {S T:ℝ→ℝ}

theorem expTail (h:0<r) (i:0≤s) : (expMeasure r).real (Ioi s)=Real.exp (-r*s) := by
  letI:=isProbabilityMeasure_expMeasure h
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
    ←cdf_eq_real,cdf_expMeasure_eq h,if_pos i,neg_mul]
  grind

theorem expPositive (h:0<r) : ∀ᵐ b ∂expMeasure r,0<b := by
  letI:=isProbabilityMeasure_expMeasure h
  rw [ae_iff]
  change expMeasure r {b|¬0<b}=0
  have d:{b:ℝ|¬0<b}=Iic 0:=by ext;simp
  rw [d,←measureReal_eq_zero_iff,←cdf_eq_real,cdf_expMeasure_eq h]
  simp

/-- Expected centered payoff at t, given the no-reset state at s and the
    first clock ring b > s. Truncated time arguments extend the integrand
    measurably to arbitrary b. -/
def late (Q R:ℝ→(X→ℝ)→X→ℝ) (q:ℝ→X→ℝ) (o:X) (s t:ℝ) (f:X→ℝ) (b:ℝ) (x:X) :=
  if b≤t then q (max (b-s) 0) x*R (max (t-b) 0) f o else Q (t-s) f x

def AliveMass (K:ℝ→Kernel X X) (q:ℝ→X→ℝ) (a:X) :=
  ∀t,0≤t → ∀x,q t x=(K t x).real ({a}ᶜ)

namespace RestartPair
variable (p:RestartPair Q R q r a o)
include p

theorem lateBound (p₀:Kernels Q K a) (p₁:Kernels R H a) (c:Continuous f)
    (d:∀x,‖f x‖≤v) (j:s≤t) (b:ℝ) (x:X) : ‖late Q R q o s t f b x‖≤v := by
  unfold late
  split
  · have y:=p.bounds (max (b-s) 0) (le_max_right _ _) x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg y.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) y.2).trans (p₁.bound c d (le_max_right _ _) _)
  exact p₀.bound c d (sub_nonneg.mpr j) _

theorem lateMeasurable (h:AliveMass K q a) (c:Continuous f) (j:s≤t) :
    Measurable (Function.uncurry (late Q R q o s t f)) := by
  have u:Measurable (Function.uncurry (fun b:ℝ=>q (max (b-s) 0))) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact (p.survival x).comp_continuous ((continuous_id.sub continuous_const).max continuous_const)
        (fun _=>mem_Ici.mpr (le_max_right _ _))
    intro b
    have y: q (max (b-s) 0)=(fun x=>(K (max (b-s) 0) x).real ({a}ᶜ)) :=
      funext (h _ (le_max_right _ _))
    rw [y]
    exact ((K _).measurable_coe (measurableSet_singleton _).compl).ennreal_toReal
  have v:Continuous (fun b:ℝ=>R (max (t-b) 0) f o) :=
    (p.restarted.orbit c o).comp_continuous ((continuous_const.sub continuous_id).max continuous_const)
      (fun _=>mem_Ici.mpr (le_max_right _ _))
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (u.mul (v.measurable.comp measurable_fst))
    (((p.base.op _ (sub_nonneg.mpr j)).continuous _ c).measurable.comp measurable_snd)

theorem lateIntegrable (i:0<r) (p₀:Kernels Q K a) (p₁:Kernels R H a) (h:AliveMass K q a)
    (c:Continuous f) (j:s≤t) (x:X) : Integrable (fun b=>late Q R q o s t f b x) (expMeasure r) := by
  letI:=isProbabilityMeasure_expMeasure i
  obtain ⟨M,y⟩:=isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const (μ:=expMeasure r) M).mono'
    ((p.lateMeasurable h c j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ (fun b=>p.lateBound p₀ p₁ c (fun x=>y _ (mem_univ x)) j _ _))

end RestartPair

#print axioms RestartPair.lateIntegrable

end RealRestart.Transition

