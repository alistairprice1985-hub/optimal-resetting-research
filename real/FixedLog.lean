import PhysicalCount
import FixedGlobal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor
variable {w v z : ℝ→ℝ} {b c d e : ℝ} {n:ℕ}

/-- The larger length appears twice. -/
def joint (d e : ℝ) := d*e*max d e

theorem coarseGlobal (g:Medium w v z b c d e K) (dl:d≤L₁) (el:e≤L₂)
    (h:GlobalRates (physicalMean g complete) n) :
    (n:ℝ)^4≤10^85*(1+K*(scaleLog K L₁ L₂)^2) := by
  have p:=g.bound
  have a:=g.lengths.2.2.2.1
  have u:=g.lengths.2.2.2.2
  have kp : 0≤K:=by linarith
  have l : 0≤min K (min L₁ L₂):=le_min kp (le_min (a.trans dl) (u.trans el))
  have v : 0≤scaleLog K L₁ L₂:=Real.log_nonneg (by linarith)
  have j:= (bridgeFourth (show 0≤K^(1/4:ℝ)*Real.sqrt (scaleLog K L₁ L₂) by positivity)).2
  rw [quartic p v] at j
  have w:=pow_le_pow_left₀ (show 0≤(n:ℝ) by positivity)
    (countAt g dl el (.inl (localOfGlobal h))) 4
  rw [mul_pow,Phi] at w
  linarith [mul_nonneg kp (sq_nonneg (scaleLog K L₁ L₂))]

theorem fixedLog (kp : 1≤K) (l:0≤d) (r:0≤e) :
    (scaleLog K d e)^2≤d*e := by
  have x : 0≤min K (min d e) := le_min (by linarith) (le_min l r)
  have a:=Real.log_le_sub_one_of_pos (show 0<1+min K (min d e) by linarith)
  have z : 0≤scaleLog K d e := Real.log_nonneg (by linarith)
  have j:=min_le_right K (min d e)
  have lo : scaleLog K d e≤min d e := by unfold scaleLog;linarith
  rw [sq]
  exact mul_le_mul (lo.trans (min_le_left _ _)) (lo.trans (min_le_right _ _)) z l

#print axioms coarseGlobal
#print axioms fixedLog

end RealRestart
