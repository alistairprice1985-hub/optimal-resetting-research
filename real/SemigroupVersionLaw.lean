import SemigroupVersion
import SemigroupPathMoments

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

theorem identicalSecondMoments {A B:Ω→ℝ}
    (fi:Integrable (fun ω=>A ω*A ω) π) (gi:Integrable (fun ω=>B ω*B ω) π)
    (hi:Integrable (fun ω=>A ω*B ω) π)
    (e:(∫ ω,B ω*B ω ∂π)=∫ ω,A ω*A ω ∂π)
    (d:(∫ ω,A ω*B ω ∂π)=∫ ω,A ω*A ω ∂π) : A =ᵐ[π] B := by
  let R (ω:Ω):=A ω*A ω+B ω*B ω-2*(A ω*B ω)
  have i:Integrable R π:=(fi.add gi).sub (hi.const_mul _)
  have n:0≤R:=fun ω=>by
    change 0≤A ω*A ω+B ω*B ω-2*(A ω*B ω)
    have := mul_self_nonneg (A ω-B ω)
    grind
  have u:(∫ ω,R ω ∂π)=0:=by
    unfold R
    have fg:Integrable (fun ω=>A ω*A ω+B ω*B ω) π:=fi.add gi
    rw [integral_sub fg (hi.const_mul 2),integral_add fi gi,integral_const_mul,d,e]
    grind
  filter_upwards [(integral_eq_zero_iff_of_nonneg n i).mp u] with ω k
  change A ω*A ω+B ω*B ω-2*(A ω*B ω)=0 at k
  have g:(A ω-B ω)*(A ω-B ω)=0:=by grind
  exact sub_eq_zero.mp (mul_self_eq_zero.mp g)

theorem Tested.rightAE [Countable ι] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t,Measurable (Y t)) (v:Criterion Q a H U) (i:0≤t) {W:Ω→X} (y:Measurable W)
    (d:∀ᵐ ω ∂π,Tendsto (rationalTrace Y ω) (afterQ t) (𝓝 (W ω))) :
    W =ᵐ[π] Y t := by
  have u:∀ᵐ ω ∂π,∀ n,H n (Y t ω)=H n (W ω):=by
    rw [ae_all_iff]
    intro n
    let f:=H n
    have h:Continuous f:=v.separates.continuous n
    have z:=j.rightMoment p m v i (f:=fun _=>1) continuous_const (g:=fun x=>f x*f x) (h.mul h) W d
    simp only [one_mul] at z
    have e:=j.rightMoment p m v i h h W d
    have fi:Integrable (fun ω=>f (Y t ω)*f (Y t ω)) π:=
      composed (m t) (h.mul h)
    have gi:Integrable (fun ω=>f (W ω)*f (W ω)) π:=
      ((h.mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).comp_measurable y
    have b:Continuous (fun z:X×X=>f z.1*f z.2):=(h.comp continuous_fst).mul (h.comp continuous_snd)
    have hi:Integrable (fun ω=>f (Y t ω)*f (W ω)) π:=
      (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).comp_measurable
        ((m t).prodMk y)
    exact identicalSecondMoments fi gi hi z e
  filter_upwards [u] with ω k
  exact (v.separates.separates _ _ k).symm

theorem Tested.versionLaw [Countable ι] (j:Tested π Y Q) (p:Kernels Q K a)
    (v:Criterion Q a H U) (l:Absorbed π Y τ K a x)
    (d:MeasurableSet B) (e:∀ᵐ ω ∂π,ω∈B) (h:∀ ω∈B,RegularRecord Y H U ω) (i:0≤t) :
    version Y τ a x B t =ᵐ[π] Y t := by
  apply j.rightAE p l.coordinates v i (versionMeasurable v l d h _)
  filter_upwards [e] with ω w
  rw [versionAt w i]
  exact (h _ w).1.extendsAt v.separates i

#print axioms Tested.versionLaw

end RealRestart.Transition

