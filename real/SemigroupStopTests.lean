import SemigroupAfterStop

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

variable {σ:Ω→ℝ} {E:Set Ω} {h:ℝ}

theorem Tested.roundLaw (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (v:Stopping Y σ) (d:Known Y σ E) (i:0<h) (k:0≤t) (b:Continuous f) :
    (∫ ω in E,f (rounded Y σ h t ω) ∂π)=
      ∫ ω in E,Q t f (rounded Y σ h 0 ω) ∂π := by
  let G (n:ℕ):=E ∩ {ω|roundedIndex σ h ω=n}
  have z:∀n,MeasurableSet (G n):=d.cellMeasurable m i
  have u:Pairwise (fun n l=>Disjoint (G n) (G l)):=by
    intro n l e
    apply Set.disjoint_left.mpr
    exact fun ω y g=>e (Eq.trans (Eq.symm y.2) g.2)
  have y:E=⋃n,G n:=by
    ext ω
    simp [G]
  have q:=(p.op _ k).continuous _ b
  have l:=composed (π:=π) (v.roundedMeasurable m i t) b
  have a₀:=composed (π:=π) (v.roundedMeasurable m i 0) q
  rw [y,integral_iUnion z u l.integrableOn,integral_iUnion z u a₀.integrableOn]
  apply tsum_congr
  intro n
  have r:0≤(n:ℝ)*h:=mul_nonneg (Nat.cast_nonneg _) i.le
  have e:=j.history p m r (le_add_of_nonneg_right k) (d.cell i n) b
  rw [add_sub_cancel_left] at e
  refine Eq.trans (setIntegral_congr_fun (z n) ?_) (e.trans (setIntegral_congr_fun (z n) ?_))
  · intro ω w
    simp only [rounded,show roundedIndex σ h ω=n from w.2]
  intro ω w
  simp only [rounded,show roundedIndex σ h ω=n from w.2,add_zero]

theorem Tested.stopLaw (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) (v:Stopping Y σ) (d:Known Y σ E) (k:0≤t) (b:Continuous f) :
    (∫ ω in E,f (afterStop Y σ t ω) ∂π)=
      ∫ ω in E,Q t f (afterStop Y σ 0 ω) ∂π := by
  have g:=v.afterIntegral (π:=π) m c k b E
  have y:=v.afterIntegral (π:=π) m c le_rfl ((p.op _ k).continuous _ b) E
  exact tendsto_nhds_unique
    (g.congr' (Eventually.of_forall (fun n=>j.roundLaw p m v d (meshPositive n) k b))) y

#print axioms Tested.stopLaw

end RealRestart.Transition

