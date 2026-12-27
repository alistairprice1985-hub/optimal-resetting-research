import FixedProduct

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor
variable {w v z : ℝ→ℝ} {b c d e : ℝ} {n:ℕ}

/-- Explicit dependence on the junction and both caps, without hidden
constants. The second branch improves the estimate for short arms. -/
def fixedScale (K b c L₁ L₂:ℝ) :=
  1+(K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)))^(1/4:ℝ)

theorem jointMin (g:Medium w v z b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:GlobalRates (physicalMean g complete) n) :
    (n:ℝ)^4≤10^87*(1+K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))) := by
  obtain ⟨_,cp,_,p,q⟩:=g.lengths
  have k:0≤K:=le_trans zero_le_one g.bound
  rcases le_total ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)) with a|a
  · rw [min_eq_left a]
    linarith [coarseGlobal g dl el h,mul_nonneg k (sq_nonneg (scaleLog K L₁ L₂))]
  rw [min_eq_right a]
  have bc:=mul_pos bp cp
  apply (mul_le_mul_iff_left₀ bc).mp
  have v:=fixedJoint g h
  have w:=mul_le_mul_of_nonneg_left (jointMono p q dl el) k
  have u:=(div_mul_cancel₀ (joint L₁ L₂) bc.ne')
  rw [mul_assoc (10^87:ℝ),add_mul,one_mul,mul_assoc K,u]
  linarith

theorem fixedUpper (g:Medium w v z b c d e K) (bp:0<b) (dl:d≤L₁) (el:e≤L₂)
    (h:GlobalRates (physicalMean g complete) n) :
    (n:ℝ)≤10^22*fixedScale K b c L₁ L₂ := by
  obtain ⟨_,cp,_,p,q⟩:=g.lengths
  have k:0≤K:=le_trans zero_le_one g.bound
  have j:0≤joint L₁ L₂ := by
    have a:=p.trans dl
    have u:=q.trans el
    unfold joint
    exact mul_nonneg (mul_nonneg a u) (a.trans (le_max_left _ _))
  let u:=K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))
  have up:0≤u:=mul_nonneg k (le_min (sq_nonneg _) (div_nonneg j (mul_pos bp cp).le))
  have t:=(bridgeFourth (show 0≤u^(1/4:ℝ) by positivity)).1
  rw [←Real.rpow_mul_natCast up,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one] at t
  have l:(n:ℝ)^4≤10^87*(1+u):=jointMin g bp dl el h
  change (n:ℝ)≤10^22*(1+u^(1/4:ℝ))
  apply unquartic (by positivity)
  rw [mul_pow]
  linarith

#print axioms fixedUpper

end RealRestart
