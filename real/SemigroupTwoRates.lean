import SemigroupShiftRates
import Mathlib.Analysis.Calculus.Deriv.Slope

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
variable {ι:Type} {r ε δ s t u v h z:ℝ} {Q R:ℝ→(X→ℝ)→X→ℝ} {a o x:X}
variable {F:ι→X→ℝ} {l:Filter ι} {σ:ι→ℝ} {q:ℝ→X→ℝ}

/-- Interpolate between two rates by running Q for s followed by R for t-s. -/
def twoRates (Q R:ℝ→(X→ℝ)→X→ℝ) (t:ℝ) (f:X→ℝ) (x:X) (s:ℝ) :=
  Q s (R (t-s) f) x

theorem twoContinuous (p:Stable Q a) (j:Stable R a) (e:Continuous f) (x:X) :
    ContinuousOn (twoRates Q R t f x) (Set.Icc 0 t) := by
  intro s i
  have k:Tendsto id (𝓝[Set.Icc 0 t] s) (𝓝 s):=tendsto_id.mono_left nhdsWithin_le_nhds
  have u:∀ᶠ v in 𝓝[Set.Icc 0 t] s,v∈Set.Icc 0 t:=self_mem_nhdsWithin
  apply p.moving (F:=fun v=>R (t-v) f)
    ((j.op _ (sub_nonneg.mpr i.2)).continuous _ e) i.1 k (u.mono (fun _ l=>l.1)) _ _ x
  · exact u.mono (fun _ l=>(j.op _ (sub_nonneg.mpr l.2)).continuous _ e)
  exact j.approach e (sub_nonneg.mpr i.2) (tendsto_const_nhds.sub k)
    (u.mono (fun _ l=>sub_nonneg.mpr l.2))

theorem twoDerivative (p:Stable Q a) (j:Stable R a) (e:Continuous f)
    (k:Continuous g) (d:InitialDerivative R f g) (i:0<s) (b:s<t)
    (h:HasDerivAt (fun u=>Q u (R (t-s) f) x) z s) :
    HasDerivAt (twoRates Q R t f x) (z-Q s (R (t-s) g) x) s := by
  have v:=sub_pos.mpr b
  have a₀:Tendsto (fun u=>s+u) (𝓝[≠] (0:ℝ)) (𝓝 s):=by
    have l:Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=s)).add l
  have c₀:∀ᶠ u in 𝓝[≠] (0:ℝ),0≤s+u:=a₀.eventually (le_mem_nhds i)
  have c₁:∀ᶠ u in 𝓝[≠] (0:ℝ),0≤t-s-u:=
    (show ∀ᶠ u in 𝓝[≠] (0:ℝ),u<t-s from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds v)).mono
      (fun _ y=>sub_nonneg.mpr (le_of_lt y))
  have c₂:∀ᶠ u in 𝓝[≠] (0:ℝ),Continuous (reverseSlope R f (t-s) u):=
    c₁.mono (fun _ l=>continuous_const.mul (((j.op _ v.le).continuous _ e).sub
      ((j.op _ l).continuous _ e)))
  have w:=p.moving ((j.op _ v.le).continuous _ k) i.le a₀ c₀ c₂ (d.backwards j e k v) x
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (h.tendsto_slope_zero.sub w).congr'
  filter_upwards [c₀,c₁] with u y l
  simp only [twoRates,smul_eq_mul,show t-(s+u)=t-s-u by grind]
  have q:=(j.op _ v.le).continuous _ e
  have r:=(j.op _ l).continuous _ e
  unfold reverseSlope
  rw [(p.op _ y).mul (q.sub r),(p.op _ y).sub q r]
  grind

#print axioms twoDerivative

end RealRestart.Transition

