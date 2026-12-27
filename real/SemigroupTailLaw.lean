import SemigroupClock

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

variable {S:ℝ→ℝ}

structure TailLaw (Q:ℝ→(X→ℝ)→X→ℝ) (K:ℝ→Kernel X X) (a x:X)
    (μ:ProbabilityMeasure (Records X)) (S:ℝ→ℝ) : Prop extends WeakLaw Q K a x μ where
  survival : ∀ t:ℝ,0≤t → (K t x).real ({a}ᶜ)=S t
  right : ∀ t:ℝ,0≤t → ∀ z:ℝ,z<S t → ∃ u:ℝ,t<u ∧ z<S u
  small : ∀ z:ℝ,0<z → ∃ t:ℝ,0≤t ∧ S t<z

def awake (a:X) (t:ℝ) : Set (Records X) := {ω|coord t ω≠a}
def later (a:X) (t:ℝ) : Set (Records X) := {ω|ENNReal.ofReal t<clock a ω}

def arrival (a:X) (ω:Records X) : ℝ := (clock a ω).toReal

theorem arrivalMeasurable (a:X) : Measurable (arrival a) :=
  (clockMeasurable a).ennreal_toReal

namespace TailLaw
variable (j:TailLaw Q K a x μ S)
include j

theorem mass (i:0≤t) : (μ:Measure (Records X)).real (awake a t)=S t := by
  rw [←j.survival _ i,←j.marginal i,map_measureReal_apply (coordCont _).measurable
    (measurableSet_singleton _).compl]
  rfl

theorem clockMatches (i:0≤t) :
    later a t =ᵐ[(μ:Measure (Records X))] awake a t := by
  apply ae_eq_of_ae_subset_of_measure_ge _ _ _ (measure_ne_top _ _)
  · filter_upwards [j.clockBefore i] with ω h v
    exact fun g=>(not_lt_of_ge (h g)) v
  · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (μ:Measure (Records X)).real (awake a t)≤(μ:Measure (Records X)).real (later a t)
    rw [j.mass i]
    by_contra! y
    obtain ⟨u,w,v⟩:=j.right t i _ y
    have d:awake a u ≤ᵐ[(μ:Measure (Records X))] later a t:=by
      filter_upwards [j.clockAfter u] with ω k p
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg i).mpr w)
        (le_of_not_gt (fun z=>p (k z)))
    rw [←j.mass (i.trans w.le)] at v
    exact not_lt_of_ge (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae d)) v
  exact (measurableSet_lt measurable_const (clockMeasurable a)).nullMeasurableSet

theorem clockMass (i:0≤t) : (μ:Measure (Records X)).real (later a t)=S t := by
  rw [←j.mass i]
  exact (measureReal_eq_measureReal_iff).mpr (measure_congr (j.clockMatches i))

theorem clockFinite : ∀ᵐ ω ∂(μ:Measure (Records X)),clock a ω≠⊤ := by
  rw [ae_iff]
  let D:Set (Records X):={ω|¬clock a ω≠⊤}
  have z:(μ:Measure (Records X)).real D=0:=by
    apply le_antisymm _ measureReal_nonneg
    by_contra! h
    obtain ⟨t,i,k⟩:=j.small _ h
    have w:D⊆later a t:=by
      intro ω v
      change ENNReal.ofReal t<clock a ω
      rw [not_not.mp v]
      exact ENNReal.ofReal_lt_top
    rw [←j.clockMass i] at k
    exact not_lt_of_ge (measureReal_mono w) k
  change (μ:Measure (Records X)) D=0
  rw [←ofReal_measureReal,z,ENNReal.ofReal_zero]

theorem arrivalMatches (i:0≤t) :
    {ω|t<arrival a ω} =ᵐ[(μ:Measure (Records X))] awake a t := by
  apply Filter.EventuallyEq.trans _ (j.clockMatches i)
  filter_upwards [j.clockFinite] with ω p
  apply propext
  change t<(clock a ω).toReal ↔ ENNReal.ofReal t<clock a ω
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top p, ENNReal.toReal_ofReal i]

theorem tail (i:0≤t) : (μ:Measure (Records X)).real {ω|t<arrival a ω}=S t := by
  rw [←j.mass i]
  exact (measureReal_eq_measureReal_iff).mpr (measure_congr (j.arrivalMatches i))

end TailLaw
#print axioms TailLaw.tail

end RealRestart.Transition

