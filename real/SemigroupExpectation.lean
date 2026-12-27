import SemigroupPartialMean

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Stopped Short.Vol
variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {τ:Ω→ℝ} {S:ℝ→ℝ} {s t h y x z:ℝ}

theorem HasTail.expectation (j:HasTail π τ S) (d:Decay S) (y:Lifetime S x) :
    Integrable τ π ∧ (∫ ω,τ ω ∂π)=x := by
  let F (n:ℕ) (ω:Ω):=ENNReal.ofReal (min (τ ω) (n:ℝ))
  have m (n:ℕ):Measurable (F n):=(j.measurable.min measurable_const).ennreal_ofReal
  have w:Monotone F:=fun _ _ i _=>ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr i))
  have u:(fun ω=>ENNReal.ofReal (τ ω))=fun ω=>⨆ n,F n ω:=by
    funext ω
    apply le_antisymm
    · obtain ⟨n,i⟩:=exists_nat_gt (τ ω)
      apply le_iSup_of_le n
      unfold F
      rw [min_eq_left i.le]
    exact iSup_le (fun n=>ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h:(∫⁻ ω,ENNReal.ofReal (τ ω) ∂π)≤ENNReal.ofReal x:=by
    rw [u,lintegral_iSup m w]
    refine iSup_le ?_
    intro n
    have i:0≤(n:ℝ):=Nat.cast_nonneg _
    unfold F
    rw [←ofReal_integral_eq_lintegral_ofReal (j.bounded i)
      (ae_of_all _ (fun ω=>le_min (j.nonneg ω) i))]
    exact ENNReal.ofReal_le_ofReal (j.upper d y i)
  have g:Integrable τ π:=by
    refine ⟨j.measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (j.nonneg _)]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨g,le_antisymm ?_ ?_⟩
  · rw [←ofReal_integral_eq_lintegral_ofReal g (ae_of_all _ j.nonneg)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (y.1 _ _ .start)).mp h
  apply y.2
  intro t z v
  exact le_trans (j.lower v) (integral_mono (j.bounded v.nn) g (fun _=>min_le_left _ _))

/-- A finite lower-sum supremum forces arbitrarily small tail values. -/
theorem smallMass (d:Decay S) (y:Lifetime S x) (k:0<z) : ∃ t,0≤t ∧ S t<z := by
  obtain ⟨t,h,i⟩:=exists_gt (x/z) |>.imp fun t ht=>And.intro
    ((div_nonneg (y.1 _ _ .start) k.le).trans ht.le) ((div_lt_iff₀ k).mp ht)
  have b:=y.1 _ _ (Lower.step .start h (fun v g l=>d.dec _ _ g l))
  rw [zero_add,sub_zero] at b
  exact ⟨t,h,lt_of_not_ge (fun p=>
    not_lt_of_ge ((mul_le_mul_of_nonneg_left p h).trans b) i)⟩

#print axioms HasTail.expectation

end RealRestart.Transition

