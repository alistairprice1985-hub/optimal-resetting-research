import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

/-- A positive normalized operator on continuous observables. -/
structure Operator (P:(X→ℝ)→X→ℝ) : Prop where
  continuous : ∀ f,Continuous f → Continuous (P f)
  positive : ∀ f,Continuous f → (∀ x:X,0≤f x) → ∀ x:X,0≤P f x
  affine : ∀ f g,Continuous f → Continuous g → ∀ (a:ℝ) (x:X),
      P (fun y=>f y+a*g y) x=P f x+a*P g x
  one : ∀ x,P (fun _=>1) x=1

namespace Operator
variable (p:Operator P)
include p

theorem zero (x:X) : P (fun _=>0) x=0 := by
  have y:=p.affine (fun _=>0) (fun _=>0) continuous_const continuous_const 1 x
  simp at y
  exact y

theorem add (i:Continuous f) (j:Continuous g) (x:X) :
    P (fun y=>f y+g y) x=P f x+P g x := by
  simpa only [one_mul] using p.affine f g i j 1 x

theorem mul (i:Continuous f) (a:ℝ) (x:X) :
    P (fun y=>a*f y) x=a*P f x := by
  simpa only [p.zero,zero_add] using p.affine (fun _=>0) f continuous_const i a x

theorem mono (i:Continuous f) (j:Continuous g) (q:∀ x,f x≤g x) (x:X) :
    P f x≤P g x := by
  have v : Continuous (fun y=>g y+(-1)*f y):=j.add (continuous_const.mul i)
  have w:=p.positive _ v (fun y=>by have:=q y;grind) x
  rw [p.affine g f j i (-1) x] at w
  grind

open CompactlySupportedContinuousMap in
theorem riesz (x:X) :
    ∃ μ:Measure X, IsProbabilityMeasure μ ∧ ∀ f:X→ℝ,Continuous f → ∫ y, f y ∂μ=P f x := by
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun h=>P h x
      map_add' := fun h k=>p.add h.continuous k.continuous x
      map_smul' := fun a h=>p.mul h.continuous a x
      monotone' := fun h k z=>p.mono h.continuous k.continuous z x }
  let μ:=RealRMK.rieszMeasure Λ
  have v (f:X→ℝ) (h:Continuous f):∫ y, f y ∂μ=P f x :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨f,h⟩,HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,v⟩
  have y:=v (fun _=>1) continuous_const
  rw [integral_const,smul_eq_mul,mul_one,p.one] at y
  rw [←ofReal_measureReal (μ:=μ) (s:=Set.univ),y,ENNReal.ofReal_one]
end Operator
#print axioms Operator.riesz

end RealRestart.Transition

