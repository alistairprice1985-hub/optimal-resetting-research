import FineOrder
import FineSize
import FineCentres

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

/-- The two regimes of the counting law. E = 1 − log ε. -/
def law (x E:ℝ) := min x (E*(1+max 0 (Real.log x-Real.log E)))

theorem nCost {E:ℝ} (p₀:2≤p) (a:p≤k) (nx:(n:ℝ)≤x) (xn:x≤10^23*(n:ℝ))
    (pe:(p:ℝ)≤E) (fit:k≤n) (good:E≤4000*p ∨ (n:ℝ)≤131072*p)
    (cap:(p:ℝ)*(1+Real.log n-Real.log p)≤16*k) :
    law x E≤10^29*k := by
  have pn: (2:ℝ)≤p:=by exact_mod_cast p₀
  have kp: (p:ℝ)≤k:=by exact_mod_cast a
  have kn: (k:ℝ)≤n:=by exact_mod_cast fit
  have pp: 0<(p:ℝ):=by linarith
  have np: 0<(n:ℝ):=by linarith
  rcases good with en|small
  · have le:=Real.log_le_log pp pe
    have lx:=Real.log_le_log (np.trans_le nx) xn
    rw [Real.log_mul (by positivity) np.ne',Real.log_pow] at lx
    push_cast at lx
    have b:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
    have i:=Real.log_le_log pp (kp.trans kn)
    have r:1+max 0 (Real.log x-Real.log E)≤
        210+(1+Real.log n-Real.log p):=by
      rcases max_choice 0 (Real.log x-Real.log E) with e|e <;> rw [e] <;>linarith
    apply (min_le_right _ _).trans
    have v:=mul_le_mul en r (by linarith [le_max_left (0:ℝ) (Real.log x-Real.log E)])
      (by positivity)
    linarith
  apply (min_le_left _ _).trans
  linarith

theorem layout (b:(10:ℝ)^15≤n) (nx:(n:ℝ)≤x) (xn:x≤10^23*(n:ℝ))
    (ep:0<ε) (h:4000*(1+Real.log x)≤1-Real.log ε) :
    ∃ k p:ℕ, 1≤k ∧ law x (1-Real.log ε)≤10^29*k ∧ ε≤scale p^13 ∧
      Budget n k (scale p) ∧ Centres n k (scale p) (node (shrink p)) := by
  have g:=Real.log_le_log (show 0<(n:ℝ) by linarith) nx
  obtain ⟨p,i,j,l,u,pe,y⟩:=chooseP b (by linarith) ep
  obtain ⟨k,q,s,v,z⟩:=chooseK i l
  have t:=budget i j (by omega) s
  exact ⟨k,p,by omega,nCost i q nx xn pe s y z,u,t,centres i t v⟩
#print axioms layout

end Spacing

end RealRestart
