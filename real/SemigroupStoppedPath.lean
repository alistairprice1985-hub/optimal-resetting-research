import SemigroupTailLaw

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

/-- Correct the value at time zero on exceptional trajectories. -/
def delay (a x:X) (ω:Records X) : ℝ :=
  if x=a then 0 else if 0<arrival a ω then arrival a ω else 1

/-- Use the absorbing state for every t at and after the clock, and
    remove any stray target observations strictly before it. -/
def trajectory (a x:X) (t:ℝ) (ω:Records X) : X :=
  if t=0 then x else if delay a x ω≤t then a else if coord t ω=a then x else coord t ω

theorem delayMeasurable (a x:X) : Measurable (delay a x) := by
  unfold delay
  by_cases i:x=a
  · simp only [if_pos i]
    exact measurable_const
  simp only [if_neg i]
  exact Measurable.ite (measurableSet_lt measurable_const (arrivalMeasurable _))
    (arrivalMeasurable _) measurable_const

theorem trajectoryMeasurable (a x:X) (t:ℝ) : Measurable (trajectory a x t) := by
  unfold trajectory
  by_cases i:t=0
  · simp only [if_pos i]
    exact measurable_const
  simp only [if_neg i]
  exact Measurable.ite (measurableSet_le (delayMeasurable _ _) measurable_const)
    measurable_const (Measurable.ite ((coordCont _).measurable (measurableSet_singleton _))
    measurable_const (coordCont _).measurable)

theorem delayNonneg (a x:X) (ω:Records X) : 0≤delay a x ω := by
  unfold delay
  grind

theorem trajectoryInitial (a x:X) (ω:Records X) : trajectory a x 0 ω=x := by
  rw [trajectory,if_pos rfl]

theorem hit (a x:X) (ω:Records X) (i:0≤t) :
    trajectory a x t ω=a ↔ delay a x ω≤t := by
  unfold trajectory delay
  grind

theorem hitSet (a x:X) (ω:Records X) :
    {t:ℝ|0≤t ∧ trajectory a x t ω=a}=Set.Ici (delay a x ω) := by
  ext t
  constructor
  · exact fun h=>(hit _ _ _ h.1).mp h.2
  intro h
  have i:=(delayNonneg _ _ _).trans h
  exact ⟨i,(hit _ _ _ i).mpr h⟩

namespace TailLaw
variable (j:TailLaw Q K a x μ S)
include j

theorem fromStart : ∀ᵐ ω ∂(μ:Measure (Records X)),coord 0 ω=x := by
  have p:=j.marginal (t:=0) le_rfl
  rw [j.kernels.dirac] at p
  rw [ae_iff]
  change (μ:Measure (Records X)) (coord 0 ⁻¹' ({x}ᶜ))=0
  rw [←Measure.map_apply (coordCont _).measurable (measurableSet_singleton _).compl,p]
  simp

theorem correctedClock : delay a x =ᵐ[(μ:Measure (Records X))] arrival a := by
  filter_upwards [j.fromStart,j.arrivalMatches le_rfl] with ω d v
  have b:0<arrival a ω ↔ coord 0 ω≠a:=Iff.of_eq v
  rw [d] at b
  have l:0≤arrival a ω:=ENNReal.toReal_nonneg
  unfold delay
  grind

theorem correctedPath (i:0≤t) : trajectory a x t =ᵐ[(μ:Measure (Records X))] coord t := by
  rcases i.eq_or_lt with h|h
  · rw [←h]
    filter_upwards [j.fromStart] with ω d
    rw [trajectoryInitial,d]
  filter_upwards [j.correctedClock,j.arrivalMatches i] with ω e v
  have b:t<arrival a ω ↔ coord t ω≠a:=Iff.of_eq v
  rw [trajectory,e]
  grind

theorem correctedMass (i:0≤t) : (μ:Measure (Records X)).real {ω|t<delay a x ω}=S t := by
  rw [←j.tail i]
  apply (measureReal_eq_measureReal_iff).mpr
  apply measure_congr
  filter_upwards [j.correctedClock] with ω e
  exact congrArg (t<·) e

theorem actualMarginal (i:0≤t) :
    (μ:Measure (Records X)).map (trajectory a x t)=K t x :=
  (Measure.map_congr (j.correctedPath i)).trans (j.marginal i)

end TailLaw
#print axioms TailLaw.correctedPath
#print axioms hitSet

end RealRestart.Transition

