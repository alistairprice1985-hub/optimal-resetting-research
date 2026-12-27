import SemigroupRestartPair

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

/-- Renewal at the time of the first reset, for a reward vanishing at a. -/
def FirstReset (Q R:ℝ→(X→ℝ)→X→ℝ) (q:ℝ→X→ℝ) (r:ℝ) (o:X) (f:X→ℝ) :=
  ∀t:ℝ,0≤t → ∀x:X,R t f x=Real.exp (-r*t)*Q t f x+
    ∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) f o

theorem RestartPair.core (p:RestartPair Q R q r a o) (e:Continuous f) (k:Continuous g)
    (w:f a=0) (y:g a=0) (d:InitialDerivative R f g) : FirstReset Q R q r o f := by
  intro t b x
  have c:=p.weightContinuous (t:=t) e x
  have h:=(p.sourceContinuous (t:=t) e x).neg
  have u:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le b c
    (fun s l=>p.weightDerivative e k w y d x l.1 l.2) (h.intervalIntegrable_of_Icc b)
  rw [intervalIntegral.integral_neg] at u
  simp only [weighted,twoRates,sub_self,sub_zero,p.restarted.initial _ e,mul_zero,Real.exp_zero,
    p.base.initial _ ((p.restarted.op _ b).continuous _ e),one_mul] at u
  grind

namespace FirstReset
variable (p:RestartPair Q R q r a o)
include p

theorem sub (u:FirstReset Q R q r o f) (v:FirstReset Q R q r o g)
    (e:Continuous f) (k:Continuous g) : FirstReset Q R q r o (fun x=>f x-g x) := by
  intro t b x
  have h: (∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) (fun x=>f x-g x) o)=
      ∫ s in (0:ℝ)..t,resetDensity q r x s*R (t-s) f o-resetDensity q r x s*R (t-s) g o:=by
    apply intervalIntegral.integral_congr
    intro s i
    rw [Set.uIcc_of_le b] at i
    dsimp only
    rw [(p.restarted.op _ (sub_nonneg.mpr i.2)).sub e k,mul_sub]
  rw [h,intervalIntegral.integral_sub ((p.sourceContinuous e x).intervalIntegrable_of_Icc b)
    ((p.sourceContinuous k x).intervalIntegrable_of_Icc b),
    (p.restarted.op _ b).sub e k,(p.base.op _ b).sub e k,u _ b x,v _ b x]
  grind

theorem mul (u:FirstReset Q R q r o f) (e:Continuous f) (z:ℝ) :
    FirstReset Q R q r o (fun x=>z*f x) := by
  intro t b x
  have h: (∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) (fun x=>z*f x) o)=
      ∫ s in (0:ℝ)..t,z*(resetDensity q r x s*R (t-s) f o):=by
    apply intervalIntegral.integral_congr
    intro s i
    rw [Set.uIcc_of_le b] at i
    dsimp only
    rw [(p.restarted.op _ (sub_nonneg.mpr i.2)).mul e,mul_left_comm]
  rw [h,intervalIntegral.integral_const_mul,(p.restarted.op _ b).mul e,(p.base.op _ b).mul e,
    u _ b x]
  grind
end FirstReset

#print axioms RestartPair.core
#print axioms FirstReset.sub

end RealRestart.Transition

