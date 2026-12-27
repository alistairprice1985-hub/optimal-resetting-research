import SemigroupClockCost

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

/-- Expected exponential reward for a continuation of value V. -/
def prize (r t V:ℝ) (b:ℝ) :=
  if ringTime b<t then Real.exp (r*ringTime b)*V else Real.exp (r*t)

theorem prizeIntegrable (i:0<r) (t V:ℝ) : Integrable (prize r t V) (expMeasure r) := by
  letI:=isProbabilityMeasure_expMeasure i
  have m:Measurable (prize r t V):=
    Measurable.ite (measurableSet_lt ringMeasurable measurable_const)
      (((measurable_const.mul ringMeasurable).exp).mul measurable_const) measurable_const
  refine (integrable_const (μ:=expMeasure r) (Real.exp (r*t)*‖V‖+Real.exp (r*t))).mono'
    m.aestronglyMeasurable ?_
  filter_upwards with b
  unfold prize
  split
  · rename_i h
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le i.le)) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem prizeAverage (i:0<r) (h:0≤t) (V:ℝ) :
    (∫ b,prize r t V b ∂expMeasure r)=1+r*t*V := by
  letI:=isProbabilityMeasure_expMeasure i
  letI:=expNoAtoms r
  have d:=prizeIntegrable i t V
  have u:Disjoint (Ioc 0 t) (Ioi t):=Set.disjoint_left.mpr (fun _ k j=>not_lt.mpr k.2 j)
  have q:(∫ b in Ioi t,prize r t V b ∂expMeasure r)=1:=by
    have a: (∫ b in Ioi t,prize r t V b ∂expMeasure r)=
        ∫ _ in Ioi t,Real.exp (r*t) ∂expMeasure r:=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro b k
      have e:=mem_Ioi.mp k
      rw [prize,ringTime,if_pos (h.trans_lt e),if_neg (not_lt.mpr e.le)]
    rw [a,setIntegral_const,smul_eq_mul,expTail i h,←Real.exp_add]
    rw [show -r*t+r*t=0 by grind,Real.exp_zero]
  have p:(∫ b in Ioc 0 t,prize r t V b ∂expMeasure r)=r*t*V:=by
    have y:(∫ b in Ioc 0 t,prize r t V b ∂expMeasure r)=
        ∫ b in Ioc 0 t,Real.exp (r*b)*V ∂expMeasure r:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae ((expMeasure r).ae_ne t)]
        with b k z
      rw [prize,ringTime,if_pos k.1,if_pos (lt_of_le_of_ne k.2 z)]
    rw [y,expDensityIoc i le_rfl,←intervalIntegral.integral_of_le h]
    have k (b:ℝ):Real.exp (-r*b)*r*(Real.exp (r*b)*V)=r*V:=by
      rw [mul_comm _ r,mul_assoc,←mul_assoc (Real.exp _),←Real.exp_add,
        show -r*b+r*b=0 by grind,Real.exp_zero,one_mul]
    simp_rw [k]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    grind
  have m: (expMeasure r).restrict (Ioi 0)=expMeasure r:=
    Measure.restrict_eq_self_of_ae_mem (expPositive i)
  rw [←m,←Ioc_union_Ioi_eq_Ioi h,setIntegral_union u measurableSet_Ioi d.integrableOn
    d.integrableOn,p,q,add_comm]

#print axioms prizeAverage

end RealRestart.Transition

