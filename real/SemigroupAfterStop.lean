import SemigroupStoppingGrid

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

variable {σ:Ω→ℝ} {E:Set Ω} {h:ℝ}

def meshWidth (n:ℕ):ℝ:=1/((n:ℝ)+1)
def afterStop (Y:ℝ→Ω→X) (σ:Ω→ℝ) (t:ℝ) (ω:Ω):=Y (σ ω+t) ω

theorem meshPositive (n:ℕ):0<meshWidth n:=by unfold meshWidth;positivity

theorem roundBounds (i:0<h) {s:ℝ} (b:0≤s) :
    s≤(⌈s/h⌉₊:ℝ)*h ∧ (⌈s/h⌉₊:ℝ)*h<s+h := by
  have y:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg b i.le)) i
  rw [add_mul,one_mul,div_mul_cancel₀ _ i.ne'] at y
  exact ⟨(div_le_iff₀ i).mp (Nat.le_ceil _),y⟩

theorem roundTends {W:ℝ→X} (c:Cadlag W) (b:0≤s) (i:0≤t) :
    Tendsto (fun n=>W ((⌈s/meshWidth n⌉₊:ℝ)*meshWidth n+t)) atTop (𝓝 (W (s+t))) := by
  have y:ContinuousWithinAt W (Set.Ici (s+t)) (s+t):=
    continuousWithinAt_Ioi_iff_Ici.mp (c.right _ (add_nonneg b i))
  apply y.tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  have e:Tendsto meshWidth atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · have h:Tendsto (fun n=>s+t+meshWidth n) atTop (𝓝 (s+t)):=by
      simpa using (tendsto_const_nhds (x:=s+t)).add e
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact fun n=>add_le_add_left (roundBounds (meshPositive n) b).1 _
    intro n
    have :=(roundBounds (meshPositive n) b).2
    grind
  exact Eventually.of_forall (fun n=>add_le_add_left (roundBounds (meshPositive n) b).1 _)

theorem Stopping.afterMeasurable (v:Stopping Y σ) (m:∀t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) (i:0≤t) :
    Measurable (afterStop Y σ t) := by
  apply measurable_of_tendsto_metrizable' (f:=fun n=>rounded Y σ (meshWidth n) t)
    atTop (fun n=>v.roundedMeasurable m (meshPositive n) _)
  rw [tendsto_pi_nhds]
  exact fun ω=>roundTends (c ω) (v.1 ω) i

theorem Stopping.afterIntegral (v:Stopping Y σ) (m:∀t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) (i:0≤t) (b:Continuous f) (E:Set Ω) :
    Tendsto (fun n=>∫ ω in E,f (rounded Y σ (meshWidth n) t ω) ∂π)
      atTop (𝓝 (∫ ω in E,f (afterStop Y σ t ω) ∂π)) := by
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn b.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _=>C)
    (fun n=>(b.measurable.comp (v.roundedMeasurable m (meshPositive n) _)).aestronglyMeasurable)
    (integrable_const _) (fun _=>ae_of_all _ (fun _=>hC _ (Set.mem_univ _)))
  exact ae_of_all _ (fun ω=>(b.tendsto _).comp (roundTends (c ω) (v.1 ω) i))

#print axioms Stopping.afterIntegral

end RealRestart.Transition

