import PositionCapShapes
import PositionCapUpper
import PositionCapCoarse
import FineMaximum
import FineLargeBound

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


theorem shifted (xp:1≤x) (yp:0<y) (cap:y≤8*x) (ep:1≤E) :
    E*(1+window y E)≤8*(E*(1+window x E)):=by
  have h:=Real.log_le_log yp cap
  rw [Real.log_mul (by norm_num) (by linarith : x≠0)] at h
  have g:=Real.log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  have z:0≤window x E:=le_max_left _ _
  have t:Real.log x-Real.log E≤window x E:=le_max_right _ _
  have v:window y E≤7+window x E:=max_le (by linarith) (by linarith)
  have p:1+window y E≤8*(1+window x E):=by linarith
  linarith [mul_le_mul_of_nonneg_left p (zero_le_one.trans ep)]

theorem power (xp:1≤x) (qt:2≤q) :
    ∃k:ℕ,256*x^4≤q^k ∧ (k:ℝ)+24≤33*(1+Real.log x/Real.log q):=by
  have qp:0<q:=by linarith
  have px:0<x:=by linarith
  have l:=Real.log_pos (show 1<q by linarith)
  have y:0≤Real.log x/Real.log q:=div_nonneg (Real.log_nonneg xp) l.le
  let k:=⌈4*Real.log x/Real.log q⌉₊
  have i:4*Real.log x/Real.log q≤(k:ℝ):=Nat.le_ceil _
  have j:(k:ℝ)<4*Real.log x/Real.log q+1:=Nat.ceil_lt_add_one (by rw [mul_div_assoc];linarith)
  have h:x^4≤q^k:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    exact (div_le_iff₀ l).mp i
  have u:256≤q^8:=by
    have a:=pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) qt 8
    norm_num at a
    exact a
  refine ⟨8+k,?_,?_⟩
  · rw [pow_add]; exact mul_le_mul u h (by positivity) (by positivity)
  rw [Nat.cast_add,Nat.cast_ofNat]
  rw [mul_div_assoc] at j
  linarith

/-- Uniform upper bound for a prescribed junction and relative barrier
    1 + ε. Either arm may be absent, and both caps may be attained. -/
theorem upper (g:Medium w v w₂ b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (ep:0<ε) (em:ε≤1) (a:Achieves (1+ε) (physicalMean g complete) n) :
    (n:ℝ)≤10^29*resolutionScale (fixedScale K b c L₁ L₂) ε:=by
  obtain ⟨_,cp,_,dp,sp⟩:=g.lengths
  let x:=fixedScale K b c L₁ L₂
  let E:=1-Real.log ε
  have xp:1≤x:=(lowerOne g.bound bp cp (dp.trans dl) (sp.trans el)).1
  have he:1≤E:=by unfold E;linarith [Real.log_nonpos ep.le em]
  have pos:1≤E*(1+window x E):=by
    have z:0≤window x E:=le_max_left _ _
    linarith [mul_nonneg (zero_le_one.trans he) z]
  change (n:ℝ)≤10^29*resolutionScale x ε
  rw [resolutionScale_eq (by linarith) ep em]
  change (n:ℝ)≤10^29*min x (E*(1+window x E))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤10^29)]
  refine le_min ?_ ?_
  · have h:(n:ℝ)≤10^22*x:=fixedUpper g bp dl el (satisfies a)
    linarith
  by_cases cut:d=0 ∨ e=0
  · have h:(n:ℝ)≤1:=by exact_mod_cast missingArm g cut a
    linarith
  have d₀:=dp.lt_of_ne (fun h=>cut (.inl h.symm))
  have e₀:=sp.lt_of_ne (fun h=>cut (.inr h.symm))
  have l:=d₀.trans_le dl
  have r:=e₀.trans_le el
  rcases classify g.bound bp cp l r (x:=x) rfl with ⟨cap,_⟩|⟨D,h⟩
  · have u:(n:ℝ)≤10^28*(E*(1+window (Phi K L₁ L₂) E)):=le_trans
      (ceiling l r g dl el ep em a)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    obtain ⟨_,_,_,p⟩:=ceilingPhi g.bound l.le r.le
    have v:=shifted xp (zero_lt_one.trans_le p) cap he
    linarith
  obtain ⟨i,p,j,_,s,size,cost⟩:=choices g.bound xp h.size h.pos.le ep em (E:=E) rfl
  obtain ⟨M,t,lev,u⟩:=a
  have count:=Prism.PositionCap.upper (i:=i) complete g bp d₀ e₀
    (by linarith [h.left]) (by linarith [h.right]) (le_max_left _ _) (le_max_right _ _)
    (h.cost d e dp sp dl el) size h.pos ep em s (RealRestart.canonical g) u lev
  linarith [count.trans cost]

/-- Uniform large-barrier analogue. -/
theorem large (g:Medium w v w₂ b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (qt:2≤q) (a:Achieves q (physicalMean g complete) n) :
    (n:ℝ)≤33*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q):=by
  obtain ⟨_,cp,_,dp,sp⟩:=g.lengths
  let x:=fixedScale K b c L₁ L₂
  have xp:1≤x:=(lowerOne g.bound bp cp (dp.trans dl) (sp.trans el)).1
  obtain ⟨k,budget,cost⟩:=power xp qt
  apply le_trans _ cost
  suffices h:n≤k+24 by exact_mod_cast h
  by_cases cut:d=0 ∨ e=0
  · have :=missingArm g cut a; omega
  have d₀:=dp.lt_of_ne (fun h=>cut (.inl h.symm))
  have e₀:=sp.lt_of_ne (fun h=>cut (.inr h.symm))
  rcases classify g.bound bp cp (d₀.trans_le dl) (e₀.trans_le el) (x:=x) rfl with
    ⟨_,cap⟩|⟨D,h⟩
  · exact largeCount g dl el qt (cap.trans budget) a
  obtain ⟨M,t,lev,u⟩:=a
  have kp:=zero_lt_one.trans_le g.bound
  have dpos:=h.pos
  have pay:K*D^2≤q^k:=by linarith [h.size,show 0≤x^4 by positivity]
  exact Prism.PositionCap.coarse complete g bp d₀ e₀
    (by linarith [h.left]) (by linarith [h.right]) (le_max_left _ _) (le_max_right _ _)
    (h.cost d e dp sp dl el) (by positivity) (RealRestart.canonical g) u lev qt pay

#print axioms upper
#print axioms large
end RealRestart.Spacing.PositionCap
