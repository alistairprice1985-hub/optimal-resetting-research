import SemigroupSpliceHistory
import SemigroupAliveTest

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

def payoff (π:Measure Ω) (ν:Measure Λ) (Z:ℝ→Ω→X) (Y:ℝ→Λ→X)
    (τ:Ω→ℝ) (F:Records X→ℝ) (t:ℝ) (f:X→ℝ) (b:ℝ) :=
  ∫ z,F (bundle (slice Z Y τ b) z)*f (slice Z Y τ b t z) ∂π.prod ν

theorem payoffJoint (l:Absorbed π Z τ K a x) (y:Absorbed ν Y σ H a o)
    (e:Continuous F) (w:Uses G s F) (c:Continuous f) (t b:ℝ) :
    payoff π ν Z Y τ F t f b=
      ∫ ω,∫ η,F (bundle (slice Z Y τ b) (ω,η))*f (slice Z Y τ b t (ω,η)) ∂ν ∂π :=
  integral_prod _ (w.integrableMul e (sliceMeasurable l y.coordinates _) a c t)

theorem payoffEarly (l:Absorbed π Z τ K a x) (y:Absorbed ν Y σ H a o)
    (p:Kernels R H a) (j:Tested ν Y R) (e:Continuous F) (w:Uses G s F) (c:Continuous f)
    (z:f a=0) (i:0<b) (k:b≤s) (v:s≤t) :
    payoff π ν Z Y τ F t f b=payoff π ν Z Y τ F s (R (t-s) f) b := by
  have g:=sub_nonneg.mpr v
  rw [payoffJoint l y e w c,payoffJoint l y e w ((p.op _ g).continuous _ c)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases r:b<τ ω
  · have d (η:Λ):bundle (slice Z Y τ b) (ω,η)=joined Z ω b (bundle Y η):=by
      funext u
      simp only [coord,bundle,slice,r,true_and,joined]
    have a₀:=j (s-b) (t-b) (sub_nonneg.mpr k) (sub_le_sub_right v b) _ _
      (e.comp (joinedCont Z ω b)) (w.joined Z ω b) _ c
    rw [show t-b-(s-b)=t-s by grind] at a₀
    simp only [d,slice,r,k,k.trans v,true_and,if_true]
    exact a₀
  have d:τ ω≤s:=(not_lt.mp r).trans k
  have z₀:Z s ω=a:=(l.atTime (i.le.trans k) _).mp d
  have z₁:Z t ω=a:=(l.atTime (i.le.trans (k.trans v)) _).mp (d.trans v)
  simp only [slice,r,false_and,if_false,z₀,z₁,p.fixed _ g _ c,z,mul_zero]

theorem payoffLate (l:Absorbed π Z τ K a x) (y:Absorbed ν Y σ H a o)
    (p₀:Kernels Q K a) (p₁:Kernels R H a) (j:Tested π Z Q) (h:AliveMass K q a)
    (e:Continuous F) (w:Uses G s F) (c:Continuous f) (z:f a=0) (i:0≤s) (k:s<b) (v:s≤t) :
    payoff π ν Z Y τ F t f b=∫ ω,F (bundle Z ω)*late Q R q o s t f b (Z s ω) ∂π := by
  rw [payoffJoint l y e w c]
  simp_rw [w.beforeRing Z Y τ k]
  by_cases g:b≤t
  · have u:=sub_nonneg.mpr g
    have d (ω:Ω):(∫ η,F (bundle Z ω)*f (slice Z Y τ b t (ω,η)) ∂ν)=
        F (bundle Z ω)*(if b<τ ω then (1:ℝ) else 0)*R (t-b) f o:=by
      by_cases r:b<τ ω
      · simp only [slice,r,g,true_and,if_true,mul_one]
        rw [integral_const_mul,←(p₁.measures _ u).integral _ _ c,←y.marginal _ u,
          integral_map (y.coordinates _).aemeasurable c.measurable.aestronglyMeasurable]
      have z₁:Z t ω=a:=(l.atTime (i.trans v) _).mp ((not_lt.mp r).trans g)
      simp [slice,r,z₁,z]
    simp_rw [d,integral_mul_const,j.alive p₀ h l i k.le e w]
    simp only [late,if_pos g,max_eq_left (sub_nonneg.mpr k.le),max_eq_left u,←mul_assoc,
      integral_mul_const]
  simpa only [slice,g,and_false,if_false,integral_const,probReal_univ,one_smul,late]
    using j _ _ i v G _ e w _ c

#print axioms payoffEarly
#print axioms payoffLate

end RealRestart.Transition

