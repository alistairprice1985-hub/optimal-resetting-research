import SemigroupClockCost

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

theorem capIntegrable {G:Ω→ℝ} (m:Measurable G) (y:∀ω,0≤G ω) (n:ℕ) :
    Integrable (fun ω=>min (G ω) (n:ℝ)) π := by
  apply (integrable_const (μ:=π) (n:ℝ)).mono' (m.min measurable_const).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (y _) (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem integrableByCaps {G:Ω→ℝ} (m:Measurable G) (y:∀ω,0≤G ω)
    (v:∀n:ℕ,(∫ ω,min (G ω) (n:ℝ) ∂π)≤z) : Integrable G π := by
  let F (n:ℕ) (ω:Ω):=ENNReal.ofReal (min (G ω) (n:ℝ))
  have d (n:ℕ):Measurable (F n):=(m.min measurable_const).ennreal_ofReal
  have w:Monotone F:=fun _ _ i _=>ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr i))
  have u:(fun ω=>ENNReal.ofReal (G ω))=fun ω=>⨆ n,F n ω:=by
    funext ω
    apply le_antisymm
    · obtain ⟨n,i⟩:=exists_nat_gt (G ω)
      apply le_iSup_of_le n
      unfold F
      rw [min_eq_left i.le]
    exact iSup_le (fun n=>ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h:(∫⁻ ω,ENNReal.ofReal (G ω) ∂π)≤ENNReal.ofReal z:=by
    rw [u,lintegral_iSup d w]
    refine iSup_le ?_
    intro n
    unfold F
    rw [←ofReal_integral_eq_lintegral_ofReal (capIntegrable m y n)
      (ae_of_all _ (fun ω=>le_min (y ω) (Nat.cast_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (v n)
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (y _)]
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

def moment (r:ℝ) (t:ℝ):=Real.exp (r*t)
def truncatedMoment (r:ℝ) (n:ℕ) (t:ℝ):=min (moment r t) (n:ℝ)

theorem momentMeasurable (r:ℝ): Measurable (moment r):=
  (measurable_const.mul measurable_id).exp

theorem truncatedMeasurable (r:ℝ) (n:ℕ):Measurable (truncatedMoment r n):=
  (momentMeasurable r).min measurable_const

theorem truncatedIntegrable (r:ℝ) (n:ℕ) (m:Measurable τ) :
    Integrable (fun ω=>truncatedMoment r n (τ ω)) π :=
  capIntegrable ((momentMeasurable r).comp m) (fun _=>(Real.exp_pos _).le) n

#print axioms integrableByCaps

end RealRestart.Transition

