import SemigroupFixedRing
import SemigroupLateWindow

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

/-- A no-reset experiment, an independent experiment from the launch point
    under the reset law, and the renewal equation connecting their kernels. -/
structure Splicing (π:Measure Ω) (ν:Measure Λ) (Z:ℝ→Ω→X) (Y:ℝ→Λ→X) (τ:Ω→ℝ) (σ:Λ→ℝ)
    (Q R:ℝ→(X→ℝ)→X→ℝ) (q:ℝ→X→ℝ) (K H:ℝ→Kernel X X) (a x o:X)
    (S T:ℝ→ℝ) (u v r:ℝ) : Prop where
  base : RegularProcess π Z τ Q K a x S u
  launch : RegularProcess ν Y σ R H a o T v
  unreset : Kernels Q K a
  reset : Kernels R H a
  pair : RestartPair Q R q r a o
  alive : AliveMass K q a
  positive : 0<r

def trial (r:ℝ) (π:Measure Ω) (ν:Measure Λ) := (expMeasure r).prod (π.prod ν)

theorem trialProbability (i:0<r) (π:Measure Ω) [IsProbabilityMeasure π] (ν:Measure Λ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (trial r π ν) := by
  letI:=isProbabilityMeasure_expMeasure i
  unfold trial
  infer_instance

namespace Splicing
variable (u₀:Splicing π ν Z Y τ σ Q R q K H a x o S T u v r)
include u₀

theorem measurable (t:ℝ) : Measurable (splice Z Y τ t) :=
  spliceMeasurable u₀.base.toAbsorbed u₀.launch.coordinates u₀.launch.regular _

theorem integral (e:Continuous F) (w:Uses G s F) (c:Continuous f) (t:ℝ) :
    (∫ z,F (bundle (splice Z Y τ) z)*f (splice Z Y τ t z) ∂trial r π ν)=
      (∫ b in Iic s,payoff π ν Z Y τ F t f b ∂expMeasure r)+
      ∫ b in Ioi s,payoff π ν Z Y τ F t f b ∂expMeasure r := by
  letI:=isProbabilityMeasure_expMeasure u₀.positive
  letI:=trialProbability u₀.positive π ν
  let L (b:ℝ):=payoff π ν Z Y τ F t f (ringTime b)
  have y:=w.integrableMul (π:=trial r π ν) e u₀.measurable x c t
  have d : Integrable L (expMeasure r):=y.integral_prod_left
  have h:L =ᵐ[expMeasure r] payoff π ν Z Y τ F t f:=by
    filter_upwards [expPositive u₀.positive] with b i
    simp only [L,ringTime,if_pos i]
  have m:=d.congr h
  refine (integral_prod _ y).trans ((integral_congr_ae h).trans ?_)
  rw [←compl_Iic,setIntegral_compl measurableSet_Iic m]
  grind

theorem after (e:Continuous F) (w:Uses G s F) (c:Continuous f) (z:f a=0)
    (i:0≤s) (j:s≤t) :
    (∫ b in Ioi s,payoff π ν Z Y τ F t f b ∂expMeasure r)=
      Real.exp (-r*s)*∫ ω,F (bundle Z ω)*R (t-s) f (Z s ω) ∂π := by
  rw [←u₀.pair.lateWindow u₀.positive u₀.unreset u₀.reset u₀.alive u₀.base.coordinates e w c z i j]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro b k
  exact payoffLate u₀.base.toAbsorbed u₀.launch.toAbsorbed u₀.unreset u₀.reset u₀.base.tests
    u₀.alive e w c z i k j

theorem centered (e:Continuous F) (w:Uses G s F) (c:Continuous f) (z:f a=0)
    (i:0≤s) (j:s≤t) :
    (∫ ω,F (bundle (splice Z Y τ) ω)*f (splice Z Y τ t ω) ∂trial r π ν)=
      ∫ ω,F (bundle (splice Z Y τ) ω)*R (t-s) f (splice Z Y τ s ω) ∂trial r π ν := by
  have b:=sub_nonneg.mpr j
  have d:=(u₀.reset.op _ b).continuous _ c
  have y: R (t-s) f a=0:=(u₀.reset.fixed _ b _ c).trans z
  rw [u₀.integral e w c,u₀.integral e w d,u₀.after e w c z i j,u₀.after e w d y i le_rfl,
    sub_self,u₀.reset.initial _ d]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (expPositive u₀.positive),ae_restrict_mem measurableSet_Iic] with b k l
  exact payoffEarly u₀.base.toAbsorbed u₀.launch.toAbsorbed u₀.reset u₀.launch.tests e w c z k l j

end Splicing

#print axioms Splicing.centered

end RealRestart.Transition

