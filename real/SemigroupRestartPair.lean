import SemigroupTwoRates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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

/-- Q is the unreset process, R the restarted process, a the absorbing point,
    o the new position, q the survival function of Q. -/
structure RestartPair (Q R:ℝ→(X→ℝ)→X→ℝ) (q:ℝ→X→ℝ) (r:ℝ) (a o:X) : Prop where
  base : Stable Q a
  restarted : Stable R a
  rate : 0≤r
  survival : ∀x,ContinuousOn (fun t=>q t x) (Set.Ici 0)
  bounds : ∀s,0≤s → ∀x,0≤q s x ∧ q s x≤1
  potential : ∀f:X→ℝ,Continuous f → f a=0 → ∃H:X→ℝ,
    Continuous H ∧ H a=0 ∧ InitialDerivative R H (fun x=>-f x)
  remove : ∀ f g:X→ℝ,Continuous f → Continuous g → f a=0 → g a=0 → InitialDerivative R f g →
      ∀x:X,∀s:ℝ,0<s → HasDerivAt (fun u=>Q u f x)
        (Q s g x+r*Q s f x-r*q s x*f o) s

def weighted (Q R:ℝ→(X→ℝ)→X→ℝ) (r t:ℝ) (f:X→ℝ) (x:X) (s:ℝ):=
  Real.exp (-r*s)*twoRates Q R t f x s

def resetDensity (q:ℝ→X→ℝ) (r:ℝ) (x:X) (s:ℝ):=Real.exp (-r*s)*r*q s x

namespace RestartPair
variable (p:RestartPair Q R q r a o)
include p

theorem weightContinuous (e:Continuous f) (x:X) :
    ContinuousOn (weighted Q R r t f x) (Set.Icc 0 t) :=
  ((continuous_const.mul continuous_id).rexp.continuousOn).mul
    (twoContinuous p.base p.restarted e x)

theorem weightDerivative (e:Continuous f) (k:Continuous g) (w:f a=0) (y:g a=0)
    (d:InitialDerivative R f g) (x:X) (i:0<s) (h:s<t) :
    HasDerivAt (weighted Q R r t f x)
      (-(resetDensity q r x s * R (t-s) f o)) s := by
  have l:=sub_nonneg.mpr h.le
  have j:=p.restarted
  have v:=j.op _ l
  have m:=p.remove _ _ (v.continuous _ e) (v.continuous _ k)
    ((j.fixed _ l _ e).trans w) ((j.fixed _ l _ k).trans y) (d.shift j e k l) x s i
  have c:=twoDerivative p.base j e k d i h m
  have a₀:HasDerivAt (fun s:ℝ=>Real.exp (-r*s)) (Real.exp (-r*s)*(-r)) s:=by
    simpa using ((hasDerivAt_id' s).const_mul (-r)).exp
  have b:=a₀.mul c
  unfold weighted
  convert b using 1
  unfold twoRates resetDensity
  grind

theorem densityContinuous (x:X) :
    ContinuousOn (resetDensity q r x) (Set.Ici 0) :=
  (((continuous_const.mul continuous_id).rexp.mul continuous_const).continuousOn).mul
    (p.survival x)

theorem sourceContinuous (e:Continuous f) (x:X) :
    ContinuousOn (fun s=>resetDensity q r x s * R (t-s) f o) (Set.Icc 0 t) :=
  ((p.densityContinuous x).mono (fun _ j=>j.1)).mul
    ((p.restarted.orbit e _).comp (continuous_const.sub continuous_id).continuousOn
      (fun _ i=>sub_nonneg.mpr i.2))
end RestartPair

#print axioms RestartPair.weightDerivative

end RealRestart.Transition

