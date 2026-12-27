import SemigroupApproximateReset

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

theorem RestartPair.firstReset (p:RestartPair Q R q r a o) (e:Continuous f) (z:f a=0) :
    FirstReset Q R q r o f := by
  intro t b x
  let Δ:=R t f x-(Real.exp (-r*t)*Q t f x+
    ∫ s in (0:ℝ)..t,resetDensity q r x s * R (t-s) f o)
  have d₀:=p.rate
  have c:0<2+r*t:=by have :=mul_nonneg d₀ b;grind
  apply sub_eq_zero.mp
  change Δ=0
  by_contra y
  have i:=abs_pos.mpr y
  let ε:=|Δ|/2/(2+r*t)
  have d:0<ε:=div_pos (half_pos i) c
  obtain ⟨g,k,u,w⟩:=p.approximate e z d
  have m:=abs_le.mp ((p.restarted.op _ b).contract k e w x)
  have n:=abs_le.mp (p.integralError k e w d.le b x)
  have l:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d₀) b)
  have a₀:|Real.exp (-r*t)*(Q t g x-Q t f x)|≤ε:=by
    rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left ((p.base.op _ b).contract k e w x) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left d.le l)
  have l₀:=abs_le.mp a₀
  have h:|Δ|≤(2+r*t)*ε:=by
    have v:=u t b x
    unfold Δ
    rw [abs_le]
    grind
  have h₀:(2+r*t)*ε=|Δ|/2:=by rw [mul_comm];exact div_mul_cancel₀ _ c.ne'
  exact not_le_of_gt (half_lt_self i) (h.trans h₀.le)

theorem RestartPair.resetFormula (p:RestartPair Q R q r a o)
    (e:Continuous f) (i:0≤t) (x:X) :
    R t f x=f a+Real.exp (-r*t)*(Q t f x-f a)+
      ∫ s in (0:ℝ)..t,resetDensity q r x s*(R (t-s) f o-f a) := by
  let g (x:X):=f x-f a
  have k:Continuous g:=e.sub continuous_const
  have y:=p.firstReset k (by simp [g]) _ i x
  have u:(∫ s in (0:ℝ)..t,resetDensity q r x s*(R (t-s) f o-f a))=
      ∫ s in (0:ℝ)..t,resetDensity q r x s*R (t-s) g o:=by
    apply intervalIntegral.integral_congr
    intro s b
    rw [Set.uIcc_of_le i] at b
    have d:=p.restarted.op _ (sub_nonneg.mpr b.2)
    dsimp only [g]
    rw [d.sub e continuous_const,d.const]
  rw [u]
  unfold g at y ⊢
  rw [(p.restarted.op _ i).sub e continuous_const,(p.restarted.op _ i).const,
    (p.base.op _ i).sub e continuous_const,(p.base.op _ i).const] at y
  grind

#print axioms RestartPair.firstReset
#print axioms RestartPair.resetFormula

end RealRestart.Transition

