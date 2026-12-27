import SemigroupSample
import RegDelta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Filter Topology Short.RI Short.Vol
variable {α β γ φ ψ χ:ℝ→ℝ}

theorem regSmooth (l:0≤L) (p:Continuous φ) : Reg L φ := by
  intro ε i
  obtain ⟨A,u,h⟩:=(edgeIff.mpr (p.continuousOn (s:=Set.Icc 0 L))).envelope complete l i
  refine ⟨fun x=>A*L*x,fun _ _ _ j _=>mul_le_mul_of_nonneg_left j (mul_nonneg u.le l),?_⟩
  intro x y a j k
  have :=h x y ⟨a,j.trans k⟩ ⟨a.trans j,k⟩
  have q:=mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show y-x≤L by grind) (sub_nonneg.mpr j)) u.le
  grind

/-- Transfer ordinary real differentiation to the edge integral convention. -/
theorem smoothPr (l:0≤L) (p:Continuous ψ) (h:∀x,HasDerivAt φ (ψ x) x) : Pr L φ ψ := by
  have d:Continuous φ:=continuous_iff_continuousAt.mpr (fun x=>(h x).continuousAt)
  have m (a b:ℝ) (j:a<b) : ∃ t,a<t ∧ t<b ∧ (b-a)*ψ t=φ b-φ a:=by
    obtain ⟨t,k,e⟩:=exists_hasDerivAt_eq_slope φ ψ j d.continuousOn (fun x _=>h x)
    exact ⟨t,k.1,k.2,by rw [mul_comm];exact (eq_div_iff (sub_pos.mpr j).ne').mp e⟩
  apply Short.RI.integrate complete (regSmooth l p)
  · intro a b u _ j _ k
    rcases j.eq_or_lt with rfl|j
    · simp
    obtain ⟨t,i,v,e⟩:=m _ _ j
    rw [←e]
    exact mul_le_mul_of_nonneg_left (k t i.le v.le) (sub_nonneg.mpr j.le)
  intro a b u _ j _ k
  rcases j.eq_or_lt with rfl|j
  · simp
  obtain ⟨t,i,v,e⟩:=m _ _ j
  rw [←e]
  exact mul_le_mul_of_nonneg_left (k t i.le v.le) (sub_nonneg.mpr j.le)

theorem smoothCurve (l:0≤L) (p:ContDiff ℝ 2 φ) :
    Curve L φ (deriv φ) (deriv (deriv φ)) := by
  have j:ContDiff ℝ 1 (deriv φ):=p.deriv'
  have k:ContDiff ℝ 0 (deriv (deriv φ)):=j.deriv'
  exact ⟨smoothPr l j.continuous (fun x=>(p.differentiable (by norm_num) x).hasDerivAt),
    smoothPr l k.continuous (fun x=>(j.differentiable one_ne_zero x).hasDerivAt)⟩

theorem flatDeriv {z:ℝ} (p:φ =ᶠ[𝓝 x] fun _=>z) :
    deriv φ x=0 ∧ deriv (deriv φ) x=0 := by
  exact ⟨by rw [p.deriv_eq];simp,by rw [p.deriv.deriv_eq];simp⟩

#print axioms smoothCurve

end RealRestart.Transition

