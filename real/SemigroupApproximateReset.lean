import SemigroupFirstReset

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

namespace RestartPair
variable (p:RestartPair Q R q r a o)
include p

theorem approximate (e:Continuous f) (z:f a=0) (b:0<ε) :
    ∃g:X→ℝ,Continuous g ∧ FirstReset Q R q r o g ∧ ∀x,|g x-f x|≤ε := by
  obtain ⟨H,c,w,d⟩:=p.potential f e z
  have n:Continuous (fun x=>-f x):=e.neg
  have y:(fun x=>-f x) a=0:=by simp [z]
  obtain ⟨h,i,j⟩:=d ε b
  have k:=p.restarted
  have m:=k.op _ i.le
  have u:=p.core c n w y d
  have v:=p.core (m.continuous _ c) (m.continuous _ n) ((k.fixed _ i.le _ c).trans w)
    ((k.fixed _ i.le _ n).trans y) (d.shift k c n i.le)
  have a₀:Continuous (fun x=>H x-R h H x):=c.sub (m.continuous _ c)
  refine ⟨_,continuous_const.mul a₀,FirstReset.mul p (FirstReset.sub p u v c (m.continuous _ c))
    a₀ h⁻¹,?_⟩
  intro x
  have q:=slopeEstimate i (abs_le.mpr (j h i le_rfl x))
  change |h⁻¹*(H x-R h H x)-f x|≤ε
  rw [abs_le] at q ⊢
  grind

theorem densityBound (i:0≤s) (x:X) :
    0≤resetDensity q r x s ∧ resetDensity q r x s≤r := by
  obtain ⟨u,v⟩:=p.bounds s i x
  have b:=p.rate
  have j:=mul_nonneg (Real.exp_pos (-r*s)).le b
  have e:Real.exp (-r*s)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr b) i)
  exact ⟨mul_nonneg j u,(mul_le_of_le_one_right j v).trans (mul_le_of_le_one_left b e)⟩

theorem integralError (e:Continuous f) (k:Continuous g) (w:∀x,|f x-g x|≤ε)
    (b:0≤ε) (l:0≤t) (x:X) :
    |(∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) f o)-
      (∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) g o)| ≤ r*ε*t := by
  rw [←intervalIntegral.integral_sub ((p.sourceContinuous e x).intervalIntegrable_of_Icc l)
    ((p.sourceContinuous k x).intervalIntegrable_of_Icc l),←Real.norm_eq_abs]
  suffices y:∀s∈Set.uIoc 0 t,
      ‖resetDensity q r x s * R (t-s) f o-resetDensity q r x s * R (t-s) g o‖≤r*ε by
    simpa only [sub_zero, abs_of_nonneg l] using intervalIntegral.norm_integral_le_of_norm_le_const y
  intro s i
  rw [Set.uIoc_of_le l] at i
  obtain ⟨h,j⟩:=p.densityBound i.1.le x
  rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg h]
  exact (mul_le_mul_of_nonneg_left
    ((p.restarted.op _ (sub_nonneg.mpr i.2)).contract e k w o) h).trans
    (mul_le_mul_of_nonneg_right j b)
end RestartPair

#print axioms RestartPair.integralError

end RealRestart.Transition

