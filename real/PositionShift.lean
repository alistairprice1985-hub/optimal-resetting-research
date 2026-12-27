import PositionWitness
import PositionFineReal

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem scaled (xp:0<x) (yp:0<y) (dp:1≤d) (s:x≤d*y) (ep:0<ε) (em:ε≤1) :
    resolutionScale x ε≤d*resolutionScale y ε:=by
  let E:=1-Real.log ε
  have e:1≤E:=by unfold E;linarith [Real.log_nonpos ep.le em]
  have p:0<d:=by linarith
  have h:=Real.log_le_log xp s
  rw [Real.log_mul p.ne' yp.ne'] at h
  have t:=Real.log_le_sub_one_of_pos p
  have f:0≤window y E:=le_max_left _ _
  have g:Real.log y-Real.log E≤window y E:=le_max_right _ _
  have u:window x E≤d-1+window y E:=max_le (by linarith) (by linarith)
  rw [resolutionScale_eq xp ep em,resolutionScale_eq yp ep em]
  change min x (E*(1+window x E))≤d*min y (E*(1+window y E))
  rw [mul_min_of_nonneg _ _ p.le]
  refine le_min ((min_le_left _ _).trans s) ((min_le_right _ _).trans ?_)
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (by linarith [le_mul_of_one_le_left f dp]) (by linarith)

theorem liftBound (xp:0<x) (yp:0<y) (a:0<d) (b:d≤1) (s:d^64*x≤10^64*y)
    (ep:0<ε) (em:ε≤1) :
    d^64*resolutionScale x ε≤10^64*resolutionScale y ε:=by
  have h:x≤(10^64/d^64)*y:=by rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
  have dp:1≤10^64/d^64:=(one_le_div (by positivity)).mpr (by
    linarith [pow_le_one₀ a.le b (n:=64)])
  have u:=scaled xp yp dp h ep em
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at u
  linarith

theorem reduceBudget (xp:1≤x) (dp:0<d) (du:d≤1)
    (s:d*(1+Real.log x)≤10*(1+Real.log (1+y)))
    (ep:0<ε) (em:ε≤1):
    d^64*resolutionScale x ε≤10*((1-Real.log ε)*(1+Real.log (1+y))):=by
  let E:=1-Real.log ε
  have i:1≤E:=by unfold E;linarith [Real.log_nonpos ep.le em]
  have u:window x E≤Real.log x:=max_le (Real.log_nonneg xp) (by
    linarith [Real.log_nonneg i])
  have c:d^64*(1+window x E)≤10*(1+Real.log (1+y)):=by
    apply le_trans _ s
    exact mul_le_mul (by simpa using (pow_le_pow_of_le_one dp.le du
      (show 1≤(64:ℕ) by decide))) (by linarith) (add_nonneg zero_le_one (le_max_left _ _)) dp.le
  rw [resolutionScale_eq (by linarith) ep em]
  change d^64*min x (E*(1+window x E))≤10*(E*(1+Real.log (1+y)))
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  linarith [mul_le_mul_of_nonneg_left c (zero_le_one.trans i)]

theorem see (s:Fine.Visible smoothForm complete b c L₁ L₂ K k q):
    Smooth K b c L₁ L₂ q k:=by
  obtain ⟨w,v,x,y,g,h⟩:=s
  exact ⟨_,_,nearVertex x,nearVertex y,g,realization g,h⟩
#print axioms liftBound
#print axioms reduceBudget
#print axioms see

end RealRestart.Spacing.PositionBase
