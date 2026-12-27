import SemigroupReal
import Mathlib.MeasureTheory.Integral.Bochner.Set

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

/-- A measurable nonnegative time with the prescribed survival probabilities. -/
structure HasTail (π:Measure Ω) (τ:Ω→ℝ) (S:ℝ→ℝ) : Prop where
  measurable : Measurable τ
  nonneg : ∀ ω,0≤τ ω
  mass : ∀ t:ℝ,0≤t → π.real {ω|t<τ ω}=S t

def partialMean (π:Measure Ω) (τ:Ω→ℝ) (t:ℝ) := ∫ ω,min (τ ω) t ∂π

namespace HasTail
variable (j:HasTail π τ S)
include j

theorem bounded (i:0≤t) : Integrable (fun ω=>min (τ ω) t) π := by
  apply (integrable_const t).mono' (j.measurable.min measurable_const).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (j.nonneg _) i)]
  exact min_le_right _ _

theorem initial : partialMean π τ 0=0 := by
  unfold partialMean
  simp_rw [min_eq_right (j.nonneg _)]
  exact integral_zero _ _

theorem increments (i:0≤s) (k:s≤t) :
    partialMean π τ s+(t-s)*S t ≤ partialMean π τ t ∧
    partialMean π τ t ≤ partialMean π τ s+(t-s)*S s := by
  have l:=i.trans k
  have e (u:ℝ):MeasurableSet {ω|u<τ ω}:=measurableSet_lt measurable_const j.measurable
  let w (u:ℝ):Ω→ℝ:={ω|u<τ ω}.indicator (fun _=>t-s)
  have b (u:ℝ):Integrable (w u) π:=(integrable_const _).indicator (e u)
  have d (u:ℝ) (q:0≤u):(∫ ω,w u ω ∂π)=(t-s)*S u:=by
    unfold w
    rw [integral_indicator_const _ (e u),smul_eq_mul,j.mass _ q,mul_comm]
  unfold partialMean
  rw [←d _ i,←d _ l,←integral_add (j.bounded i) (b t),←integral_add (j.bounded i) (b s)]
  constructor
  · apply integral_mono ((j.bounded i).add (b t)) (j.bounded l)
    intro ω
    change min (τ ω) s+w t ω≤min (τ ω) t
    unfold w
    by_cases v:t<τ ω
    · rw [Set.indicator_of_mem (show ω∈{ω|t<τ ω} from v)]
      grind
    rw [Set.indicator_of_notMem (show ω∉{ω|t<τ ω} from v),add_zero]
    exact min_le_min le_rfl k
  apply integral_mono (j.bounded l) ((j.bounded i).add (b s))
  intro ω
  change min (τ ω) t≤min (τ ω) s+w s ω
  unfold w
  by_cases v:s<τ ω
  · rw [Set.indicator_of_mem (show ω∈{ω|s<τ ω} from v)]
    grind
  rw [Set.indicator_of_notMem (show ω∉{ω|s<τ ω} from v),add_zero]
  grind

theorem lower (p:Lower S t y) : y≤partialMean π τ t := by
  induction p with
  | start => exact j.initial.ge
  | @step a b r v q k p ih =>
    exact le_trans (add_le_add ih (mul_le_mul_of_nonneg_left (p b k le_rfl)
      (sub_nonneg.mpr k))) (j.increments q.nn k).1

theorem mesh (d:Decay S) (k:0<h) (n:ℕ) :
    ∃ y,Lower S ((n:ℝ)*h) y ∧ partialMean π τ ((n:ℝ)*h)+h*S ((n:ℝ)*h)≤y+h := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,j.initial]
    refine ⟨0,.start,?_⟩
    rw [zero_add,zero_add]
    exact mul_le_of_le_one_right k.le (d.range _ le_rfl).2
  | succ n ih =>
    obtain ⟨y,p,v⟩:=ih
    have l:(n:ℝ)*h≤(n.succ:ℝ)*h:=mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) k.le
    have u:=(j.increments p.nn l).2
    refine ⟨_,Lower.step (t:=S ((n.succ:ℝ)*h)) p l (fun r i m=>d.dec _ _ (p.nn.trans i) m),?_⟩
    have f:(n.succ:ℝ)*h-(n:ℝ)*h=h:=by rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
    rw [f] at u ⊢
    grind

theorem upper (d:Decay S) (y:Lifetime S x) (i:0≤t) : partialMean π τ t≤x := by
  by_contra! q
  let h:ℝ:=(partialMean π τ t-x)/2
  have k:0<h:=half_pos (sub_pos.mpr q)
  obtain ⟨n,p⟩:=exists_nat_gt (t/h)
  have j₀: t≤(n:ℝ)*h:=((div_lt_iff₀ k).mp p).le
  obtain ⟨r,v,u⟩:=j.mesh d k n
  have f:partialMean π τ t≤partialMean π τ ((n:ℝ)*h):=
    integral_mono (j.bounded i) (j.bounded v.nn) (fun ω=>min_le_min le_rfl j₀)
  have b:=mul_nonneg k.le (d.range _ v.nn).1
  have w:=y.1 _ _ v
  grind
end HasTail
#print axioms HasTail.upper

end RealRestart.Transition

