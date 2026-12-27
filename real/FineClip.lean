import FineLengths
import FineMetric

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

variable {T δ:ℝ}

def clip (T ε:ℝ):=max ε (Real.exp (-(Real.log T)/10))

theorem clipped (a:1≤T) (_ep:0<ε) (em:ε≤1) :
    ε≤clip T ε ∧ clip T ε≤1 ∧ 1≤T*clip T ε^10 := by
  have p:0<T:=by linarith
  have l:=Real.log_nonneg a
  let δ:=Real.exp (-(Real.log T)/10)
  have b:δ≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have c:1=T*δ^10:=by
    unfold δ
    rw [←Real.exp_nat_mul]
    push_cast
    rw [show 10*(-Real.log T/10)= -Real.log T by ring,Real.exp_neg,Real.exp_log p,
      mul_inv_cancel₀ p.ne']
  refine ⟨le_max_left _ _,max_le em b,?_⟩
  exact c.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right ε δ) 10) p.le)

theorem bins (p:0<δ) (v:1≤δ*2^(n+1)) : -Real.log δ ≤ (n:ℝ)+1:=by
  have h:=Real.log_nonneg v
  rw [Real.log_mul p.ne' (by positivity),Real.log_pow] at h
  push_cast at h
  have b:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left b (show 0≤(n:ℝ)+1 by positivity)]

theorem clipCounts (a:1≤T) (ep:0<ε) (em:ε≤1)
    (h:1-Real.log ε ≤4000*(1+Real.log x)) (l:1≤x) (b:x≤2+T)
    (c:T≤2^(j+1)) (v:1≤clip T ε*2^(n+1)) :
    law x (1-Real.log ε) ≤ 300000*(((j:ℝ)+1)*(n+1)):=by
  have z:=log4mul a b (show 0<x by linarith)
  have g:=Real.log_le_log (show 0<T by linarith) c
  rw [Real.log_pow] at g
  push_cast at g
  have u:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
  have e:=mul_le_mul_of_nonneg_left u (show 0≤(j:ℝ)+1 by positivity)
  have r:1+Real.log x≤5*((j:ℝ)+1):=by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have d:=bins (ep.trans_le (clipped a ep em).1) v
  have y:1-Real.log ε≤60000*((n:ℝ)+1):=by
    rcases max_choice ε (Real.exp (-Real.log T/10)) with q|q
    · unfold clip at d
      rw [q] at d
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    unfold clip at d
    rw [q,Real.log_exp] at d
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have m:=Real.log_nonpos ep.le em
  have w:=Real.log_nonneg (show 1≤1-Real.log ε by linarith)
  have w₁:=Real.log_nonneg l
  have o:1+max 0 (Real.log x-Real.log (1-Real.log ε))≤5*((j:ℝ)+1):=by
    apply le_trans _ r
    exact add_le_add (le_refl _) (max_le w₁ (by linarith))
  apply (min_le_right _ _).trans
  have s:=mul_le_mul y o (by linarith [le_max_left 0 (Real.log x-Real.log (1-Real.log ε))])
    (by positivity)
  linarith
#print axioms clipCounts

end Spacing

end RealRestart
