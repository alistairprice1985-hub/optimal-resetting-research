import FineBudget

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem atLeast (hp:0<p) (w:3840*(p:ℝ)≤n*shrink p^k) (s:i<k) :
    3840*(p:ℝ)≤n*shrink p^i := by
  have h:=pow_le_pow_of_le_one (shrinkPos p).le (shrinkLt hp).le s.le
  exact w.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem spacing (hp:0<p) (u:Budget n k (scale p))
    (w:3840*(p:ℝ)≤n*shrink p^k) (l : i<j) (r : j<k) :
    node (shrink p) i + 4*scale p ≤ node (shrink p) j := by
  have h:=atLeast hp w (l.trans r)
  have j₀:=pow_le_pow_of_le_one (shrinkPos p).le (shrinkLt hp).le
    (show i+1≤j by omega)
  rw [pow_succ] at j₀
  have g:=shrinkBound hp 1
  norm_num at g
  have p₀ : 1≤(p:ℝ) := by exact_mod_cast hp
  have o:=mul_le_mul_of_nonneg_left g (show 0≤(n:ℝ)*shrink p^i by
    exact mul_nonneg (by positivity) (pow_nonneg (shrinkPos p).le i))
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  have s:=mul_le_mul_of_nonneg_right (u.sn) (show 0≤(p:ℝ)+1 by positivity)
  have c:=mul_le_mul_of_nonneg_right j₀ (show 0≤(n:ℝ)*((p:ℝ)+1) by positivity)
  have b:=u.large
  have q:=mul_nonneg (mul_nonneg u.pos.le (show 0≤(n:ℝ) by positivity))
    (show 0≤(p:ℝ)+1 by positivity)
  apply (mul_le_mul_iff_right₀ (show 0<(n:ℝ)*((p:ℝ)+1) by
    exact mul_pos (by linarith) (by positivity))).mp
  unfold node
  linarith only [o,h,s,c,q,p₀]

theorem centres (i : 2≤p) (u:Budget n k (scale p))
    (w:3840*(p:ℝ)≤n*shrink p^k) :
    Centres n k (scale p) (node (shrink p)) := by
  have hp:0<p := by omega
  refine ⟨?_,fun _ l => below hp _ (atLeast hp w l),fun _ l =>deep hp l,
    fun _ _ l r =>spacing hp u w l r⟩
  intro j s
  have a:=atLeast hp w s
  have z:=pow_pos (shrinkPos p) j
  have p₀ : 1≤(p:ℝ) := by exact_mod_cast hp
  unfold node
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (shrinkPos p).le (shrinkLt hp).le),by linarith,
    by linarith⟩
#print axioms centres

end Spacing

end RealRestart
