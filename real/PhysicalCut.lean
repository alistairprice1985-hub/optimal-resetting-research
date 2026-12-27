import PhysicalDepth
import BoundaryCutFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open scoped ContDiff
open Boundary

def transition (d x : ℝ) := Real.smoothTransition ((2*x-d)*d⁻¹)

theorem transitionSpec : Transition transition where
  ordered d hd x y h := by
    apply Real.smoothTransition.monotone
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  range d _ x := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  zero d hd x h := Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  one d hd x h := by
    apply Real.smoothTransition.one_of_one_le
    rw [←div_eq_mul_inv,le_div_iff₀ hd]
    linarith

def UnitNearVertex (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∃a:ℝ,0<a ∧ ∀x:ℝ,x≤a → w x=1

theorem polynomialSmooth {w:ℝ→ℝ} (h:Bern.Polynomial w) : ContDiff ℝ ∞ w:=by
  induction h with
  | const => exact contDiff_const
  | ident => exact contDiff_fun_id
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

def smoothForm : Design ℝ := by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  exact transitionSpec.design

theorem nearVertex {w:ℝ→ℝ} (h:smoothForm.accepts w) : UnitNearVertex w:=by
  obtain ⟨a,v,ha,hv,rfl⟩:=h
  constructor
  · have f : ContDiff ℝ ∞ (transition a) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_fun_id).sub contDiff_const).mul contDiff_const)
    exact contDiff_const.add (f.mul ((polynomialSmooth hv).sub contDiff_const))
  refine ⟨a/2,by positivity,?_⟩
  intro x hx
  unfold cut
  rw [transitionSpec.zero a ha x (by linarith)]
  simp

def JetNearVertex (N:ℕ) (w:ℝ→ℝ) : Prop :=
  ∃p : Polynomial ℝ,∀x:ℝ,w x=1+x^(N+1)*p.eval x

theorem jetAtVertex {N:ℕ} {w:ℝ→ℝ} (h:(jets ℝ (N+1)).accepts w) :
    JetNearVertex N w ∧ w 0=1:=by
  obtain ⟨_,v,p,q⟩:=h
  obtain ⟨P,rfl⟩:=asPolynomial p
  exact ⟨⟨P,q⟩,by simpa using q 0⟩

#print axioms nearVertex
#print axioms jetAtVertex
end RealRestart
