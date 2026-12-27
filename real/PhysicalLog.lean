import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import TaperIndex

noncomputable section
namespace RealRestart
open Optical.Taper

variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

def scaleLog (K L₁ L₂ : ℝ) := Real.log (1+min K (min L₁ L₂))

def Phi (K L₁ L₂ : ℝ) :=
  1+K ^ (1/4:ℝ) * Real.sqrt (scaleLog K L₁ L₂)

theorem logAtMostOne (h : 0<x) (u : x≤1) :
    x≤2*Real.log (1+x) ∧ Real.log (1+x)≤x:=by
  have p : 0<1+x:=by linarith
  have a:=Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at a
  have b:=mul_le_mul_of_nonneg_left a p.le
  have c:=(mul_inv_cancel₀ p.ne')
  have d:=Real.log_nonneg (show 1≤1+x by linarith)
  have e:=Real.log_le_sub_one_of_pos p
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right u d]
  · linarith

theorem logBrackets (a : (2:ℝ)^k≤x) (b : x≤2^(k+1)) :
    1+(k:ℝ)≤4*Real.log (1+x) ∧ Real.log (1+x)≤2*(1+(k:ℝ)):=by
  have h:=logAtMostOne (x:=1) (by norm_num) le_rfl
  norm_num at h
  have c : 1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have v : 1≤x:=c.trans a
  have l:=Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤1+x by linarith)
  have m:=Real.log_le_log (by positivity : (0:ℝ)<2^k) (show (2:ℝ)^k≤1+x by linarith)
  have r:=Real.log_le_log (by linarith : 0<1+x) (show 1+x≤(2:ℝ)^(k+1+1) by
    rw [pow_succ];linarith)
  rw [Real.log_pow] at m r
  push_cast at r
  have i : 0≤(k:ℝ):=by positivity
  constructor <;> nlinarith

theorem indexLog (kp : 1≤K) (s : Index K L₁ L₂ u k) :
    u*(1+(k:ℝ))≤4*scaleLog K L₁ L₂ ∧ scaleLog K L₁ L₂≤2*(u*(1+(k:ℝ))):=by
  unfold scaleLog
  rcases s.modes with ⟨rfl,e⟩|⟨rfl,a,b,c,d⟩
  · have y : min L₁ L₂ = u:=by
      apply le_antisymm _ (le_min s.l s.r)
      rcases e with h|h
      · exact (min_le_left _ _).trans h.le
      · exact (min_le_right _ _).trans h.le
    rw [y,min_eq_right (s.cap.trans kp)]
    have h:=logAtMostOne s.pos s.cap
    have :=s.pos
    norm_num
    constructor <;> linarith
  rw [one_mul]
  apply logBrackets (le_min a (le_min b c))
  rcases d with i|i|i
  · exact (min_le_left _ _).trans i
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans i
  exact ((min_le_right _ _).trans (min_le_right _ _)).trans i

#print axioms indexLog
end RealRestart

