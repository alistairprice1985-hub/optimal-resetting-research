import FixedOffer
import FixedUpper

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- Removing the fourth power costs only a constant. The factor
(b c)^3 is independent of both the contrast and the lengths. -/
theorem scoreBound (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (i:1≤m) (p:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4) :
    (b*c)^3*fixedScale K b c L₁ L₂ ≤ 10^54*(m:ℝ):=by
  have q:=mul_pos bp cp
  have w:=bcCap bp cp unit
  have k:0<K:=by linarith
  have j:0<joint L₁ L₂:=by unfold joint;positivity
  let a:=K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))
  have u:0≤a:=mul_nonneg k.le (le_min (sq_nonneg _) (div_pos j q).le)
  have t:=(bridgeFourth (show 0≤a^(1/4:ℝ) by positivity)).2
  rw [←Real.rpow_mul_natCast u,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one] at t
  change (b*c)^12*a≤10^212*(m:ℝ)^4 at p
  change (b*c)^3*(1+a^(1/4:ℝ))≤_
  apply unquartic (by positivity)
  rw [mul_pow,←pow_mul,show 3*4=12 by decide,mul_pow]
  have h:1≤(m:ℝ)^4:=one_le_pow₀ (by exact_mod_cast i)
  have v:(b*c)^12≤1:=pow_le_one₀ q.le w
  linarith [mul_le_mul_of_nonneg_left t (show 0≤(b*c)^12 by positivity)]

theorem enough (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (o:Offer b c K L₁ L₂) :
    ∃ m:ℕ,1≤m ∧ (b*c)^3*fixedScale K b c L₁ L₂≤10^54*(m:ℝ) ∧
      SmoothFixed b c K L₁ L₂ m ∧ (m=1 ∨ RangeAt b c K L₁ L₂ m):=by
  rcases o with h|⟨m,i,p,q⟩
  · exact ⟨1,le_rfl,scoreBound kp bp cp unit l r le_rfl (by simpa using h),
      fixedOne kp bp cp unit l r,.inl rfl⟩
  exact ⟨m,i,scoreBound kp bp cp unit l r i p,rangeSmooth q,.inr q⟩

#print axioms enough

end Junction
end RealRestart
