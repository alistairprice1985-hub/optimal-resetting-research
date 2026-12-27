import SemigroupCylinder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}
open ProbabilityTheory
variable {Q:ℝ→(X→ℝ)→X→ℝ} {K:ℝ→Kernel X X} {a x:X} {s t u h v:ℝ}
variable {μ ν:ProbabilityMeasure (Records X)} {G D:Finset ℝ} {F:Records X→ℝ}

open scoped Classical
variable {S:ℝ→ℝ}

variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω} {Y:ℝ→Ω→X}

open Filter Topology
variable {H R:Ω→ℝ} {E:Set Ω}

def cutoff (n:ℕ) (u:ℝ) := max (1-(n:ℝ)*|u|) 0

theorem cutoffCont (n:ℕ) : Continuous (cutoff n) :=
  (continuous_const.sub (continuous_const.mul continuous_id.abs)).max continuous_const

theorem cutoffLimit (m:Measurable H) (g:Integrable R π) :
    Tendsto (fun n:ℕ=>∫ ω,cutoff n (H ω)*R ω ∂π) atTop (𝓝 (∫ ω in {ω|H ω=0},R ω ∂π)) := by
  let D: Set Ω:={ω|H ω=0}
  have d: MeasurableSet D:=m (measurableSet_singleton _)
  rw [←integral_indicator d]
  apply tendsto_integral_of_dominated_convergence (fun ω=>‖R ω‖) _ g.norm
  · intro n
    filter_upwards with ω
    have u:0≤(n:ℝ)*|H ω|:=mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have b:cutoff n (H ω)≤1:=max_le (sub_le_self _ u) zero_le_one
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0≤cutoff n (H ω) from le_max_right _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) b
  · filter_upwards with ω
    apply tendsto_const_nhds.congr'
    by_cases v:H ω=0
    · filter_upwards with n
      rw [Set.indicator_of_mem (show ω∈D from v),v]
      simp [cutoff]
    have i:=abs_pos.mpr v
    obtain ⟨n,h⟩:=exists_nat_gt (1/|H ω|)
    filter_upwards [eventually_ge_atTop n] with k t
    have z:1≤(k:ℝ)*|H ω|:=((div_lt_iff₀ i).mp (lt_of_lt_of_le h (Nat.cast_le.mpr t))).le
    rw [Set.indicator_of_notMem (show ω∉D from v),cutoff,max_eq_right (sub_nonpos.mpr z),zero_mul]
  exact fun n=>(((cutoffCont n).measurable.comp m).aestronglyMeasurable.mul g.1)

theorem composed [IsFiniteMeasure π] (m:Measurable (Y t)) (h:Continuous f) :
    Integrable (fun ω=>f (Y t ω)) π :=
  (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).comp_measurable m

theorem Tested.condition [IsFiniteMeasure π] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t:ℝ,Measurable (Y t)) (l:0≤s) (k:s≤t)
    (v:E∈cylinders Y s) (h:Continuous f) :
    (∫ ω in E,f (Y t ω) ∂π)=∫ ω in E,Q (t-s) f (Y s ω) ∂π := by
  obtain ⟨G,F,d,w,b,rfl⟩:=v
  have u:=p.op _ (sub_nonneg.mpr k)
  have y:=cutoffLimit b (composed (π:=π) (m t) h)
  have z:=cutoffLimit b (composed (π:=π) (m s) (u.continuous _ h))
  refine tendsto_nhds_unique (y.congr' ?_) z
  filter_upwards with n
  exact j _ _ l k G (fun ω=>cutoff n (F ω)) ((cutoffCont n).comp d)
    (fun ω η b=>congrArg (cutoff n) (w _ _ b)) _ h

theorem Tested.history [IsFiniteMeasure π] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t:ℝ,Measurable (Y t)) (l:0≤s) (k:s≤t)
    (v:MeasurableSet[past Y s] E) (h:Continuous f) :
    (∫ ω in E,f (Y t ω) ∂π)=∫ ω in E,Q (t-s) f (Y s ω) ∂π := by
  have y:=composed (π:=π) (m t) h
  have z:=composed (π:=π) (m s) ((p.op _ (sub_nonneg.mpr k)).continuous _ h)
  have univ: Set.univ∈cylinders Y s:=by
    exact ⟨∅,fun _=>0,continuous_const,fun _ _ _=>rfl,measurable_const,by simp⟩
  have d:=j.condition p m l k (π:=π) univ h
  rw [Measure.restrict_univ] at d
  refine MeasurableSpace.induction_on_inter (C:=fun A _=>
    (∫ ω in A,f (Y t ω) ∂π)=∫ ω in A,Q (t-s) f (Y s ω) ∂π)
    rfl (cylinderPi Y s) ?_ ?_ ?_ ?_ E (pastLe m s _ v)
  · simp
  · intro A g
    exact j.condition p m l k g h
  · intro A g i
    have q:=cylinderLe Y s _ g
    rw [setIntegral_compl q y,setIntegral_compl q z,d,i]
  intro A pair g i
  have q:∀ n,MeasurableSet (A n):=fun n=>cylinderLe Y s _ (g n)
  rw [integral_iUnion q pair y.integrableOn,integral_iUnion q pair z.integrableOn]
  exact tsum_congr i

#print axioms Tested.history

end RealRestart.Transition

