import SemigroupPair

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

def recorded (a:X) (q:ℚ) (ω:Records X) : ℝ≥0∞ :=
  if 0≤(q:ℝ) ∧ coord q ω=a then ENNReal.ofReal q else ⊤

/-- First rational observation of the target, as an infimum.
    This is measurable even for uncountable real time. -/
def clock (a:X) (ω:Records X) : ℝ≥0∞ := ⨅ q:ℚ,recorded a q ω

theorem clockMeasurable (a:X) : Measurable (clock a) := by
  apply Measurable.iInf
  intro q
  apply Measurable.ite _ measurable_const measurable_const
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const measurable_const
  exact (coordCont _).measurable (measurableSet_singleton _)

theorem clockSmall {ω:Records X} (k:clock a ω<ENNReal.ofReal t) :
    ∃ q:ℚ,0≤(q:ℝ) ∧ (q:ℝ)<t ∧ coord q ω=a := by
  obtain ⟨q,p⟩:=iInf_lt_iff.mp k
  unfold recorded at p
  split at p
  · rename_i h
    exact ⟨q,h.1,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.1).mp p,h.2⟩
  exact False.elim ((not_lt_of_ge le_top) p)

theorem clockUpper {ω:Records X} (i:0≤t) (h:∀ q:ℚ,t<(q:ℝ) → coord q ω=a) :
    clock a ω≤ENNReal.ofReal t := by
  by_contra! d
  obtain ⟨q,_,l,r⟩:=ENNReal.lt_iff_exists_rat_btwn.mp d
  have j:t<(q:ℝ):=(ENNReal.ofReal_lt_ofReal_iff_of_nonneg i).mp l
  have b:clock a ω≤recorded a q ω:=iInf_le (fun q=>recorded a q ω) q
  rw [recorded,if_pos ⟨i.trans j.le,h q j⟩] at b
  exact (not_lt_of_ge b) r

namespace WeakLaw
variable (j:WeakLaw Q K a x μ)
include j
theorem clockBefore (i:0≤t) : ∀ᵐ ω ∂(μ:Measure (Records X)),
    coord t ω=a → clock a ω≤ENNReal.ofReal t := by
  have w:∀ᵐ ω ∂(μ:Measure (Records X)),∀ q:ℚ,t<(q:ℝ) → coord t ω=a → coord q ω=a:=by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro h
    exact j.absorbing i h.le
  filter_upwards [w] with ω k y
  exact clockUpper i (fun q u=>k q u y)

theorem clockAfter (t:ℝ) : ∀ᵐ ω ∂(μ:Measure (Records X)),
    clock a ω<ENNReal.ofReal t → coord t ω=a := by
  have w:∀ᵐ ω ∂(μ:Measure (Records X)),∀ q:ℚ,0≤(q:ℝ) → (q:ℝ)<t →
      coord q ω=a → coord t ω=a:=by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro h
    exact j.absorbing i h.le
  filter_upwards [w] with ω k y
  obtain ⟨q,i,h,b⟩:=clockSmall y
  exact k q i h b
end WeakLaw
#print axioms WeakLaw.clockBefore

end RealRestart.Transition

