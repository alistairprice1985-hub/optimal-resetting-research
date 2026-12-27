import FixedUpper
import FineLengths

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


/-- In the alternative regime neither the frequency nor the barrier
    budget contains an extra power of the contrast. -/
structure ShortZone (K b c L₁ L₂ x D:ℝ) : Prop where
  left : 64*L₁≤b*c
  right : 64*L₂≤b*c
  pos : 0<D
  size : K*D^2≤64*x^4
  cost : ∀d e, 0≤d → 0≤e → d≤L₁ → e≤L₂ →
    64*K*max d e*d*e≤b*c*(K*D^2)

theorem lowerOne (kp:1≤K) (bp:0<b) (cp:0<c) (l:0≤L₁) (r:0≤L₂) :
    1≤fixedScale K b c L₁ L₂ ∧
    1+K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))≤(fixedScale K b c L₁ L₂)^4:=by
  have kn:0≤K:=zero_le_one.trans kp
  have j:0≤joint L₁ L₂:=mul_nonneg (mul_nonneg l r) (l.trans (le_max_left _ _))
  let u:=K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c))
  have up:0≤u:=mul_nonneg kn (le_min (sq_nonneg _) (div_nonneg j (mul_pos bp cp).le))
  have rp:0≤u^(1/4:ℝ):=by positivity
  have t:=(bridgeFourth rp).1
  rw [←Real.rpow_mul_natCast up,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one] at t
  exact ⟨le_add_of_nonneg_right rp,t⟩

theorem freeStock (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    stock K L₁ L₂≤4*(K*(scaleLog K L₁ L₂)^2) := by
  let u:=min 1 (min L₁ L₂)
  have h:0<u:=lt_min zero_lt_one (lt_min l r)
  have v:u≤min K (min L₁ L₂):=min_le_min kp (le_refl _)
  have t:=Real.log_le_log (show 0<1+u by linarith) (add_le_add_right v 1)
  have b:u≤2*scaleLog K L₁ L₂:=by
    unfold scaleLog
    linarith [(logAtMostOne h (min_le_left _ _)).1]
  have q:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le b 2) (zero_le_one.trans kp)
  change K*u^2≤_
  linarith

theorem freeZone (kp:1≤K) (l:0<L₁) (r:0<L₂) (xp:1≤x)
    (h:K*(scaleLog K L₁ L₂)^2≤64*x^4) :
    Phi K L₁ L₂≤8*x ∧ stock K L₁ L₂≤256*x^4:=by
  have kn:0≤K:=zero_le_one.trans kp
  have v:0≤min K (min L₁ L₂):=le_min kn (le_min l.le r.le)
  have y:0≤scaleLog K L₁ L₂:=Real.log_nonneg (le_add_of_nonneg_right v)
  have t:=(bridgeFourth (show 0≤K^(1/4:ℝ)*Real.sqrt (scaleLog K L₁ L₂) by positivity)).2
  rw [quartic kp y] at t
  have z:=pow_le_pow_left₀ zero_le_one xp 4
  refine ⟨unquartic (by linarith) ?_,by linarith [freeStock kp l r]⟩
  unfold Phi
  linarith

theorem classify (kp:1≤K) (bp:0<b) (cp:0<c) (l:0<L₁) (r:0<L₂)
    (eq:x=fixedScale K b c L₁ L₂) :
    (Phi K L₁ L₂≤8*x ∧ stock K L₁ L₂≤256*x^4) ∨ ∃D,ShortZone K b c L₁ L₂ x D:=by
  have kn:0≤K:=zero_le_one.trans kp
  have bc:=mul_pos bp cp
  let J:=joint L₁ L₂/(b*c)
  have jp:0<J:=div_pos (mul_pos (mul_pos l r) (lt_of_lt_of_le l (le_max_left _ _))) bc
  obtain ⟨xp,cap⟩:=lowerOne kp bp cp l.le r.le
  rw [←eq] at xp cap
  by_cases large:(scaleLog K L₁ L₂)^2≤64*J
  · left
    apply freeZone kp l r xp
    have s:(scaleLog K L₁ L₂)^2≤64*min ((scaleLog K L₁ L₂)^2) J:=by
      rcases le_total ((scaleLog K L₁ L₂)^2) J with h|h
      · rw [min_eq_left h];linarith [sq_nonneg (scaleLog K L₁ L₂)]
      rw [min_eq_right h];exact large
    have :=mul_le_mul_of_nonneg_left s kn
    unfold J at this
    linarith
  right
  have u:J≤(scaleLog K L₁ L₂)^2:=by linarith
  rw [min_eq_right u] at cap
  have j:J*(b*c)=joint L₁ L₂:=div_mul_cancel₀ _ bc.ne'
  have bound:64*max L₁ L₂≤b*c:=by
    have lo:64*J≤L₁*L₂:=le_trans (le_of_not_ge large) (fixedLog kp l.le r.le)
    have :=mul_le_mul_of_nonneg_right lo bc.le
    unfold joint at j
    apply (mul_le_mul_iff_left₀ (mul_pos l r)).mp
    linarith
  let D:=Real.sqrt (64*J)
  have sq:D^2=64*J:=Real.sq_sqrt (by positivity)
  have size:K*D^2≤64*x^4:=by
    rw [sq]
    unfold J
    linarith
  refine ⟨D,by linarith [le_max_left L₁ L₂],by linarith [le_max_right L₁ L₂],
    Real.sqrt_pos.2 (by positivity),size,?_⟩
  intro d e dp ep dl el
  have w:=mul_le_mul_of_nonneg_left (jointMono dp ep dl el) kn
  rw [sq]
  calc
    64*K*max d e*d*e=64*(K*joint d e):=by unfold joint;ring
    _≤64*(K*joint L₁ L₂):=by linarith
    _=b*c*(K*(64*J)):=by rw [←j];ring
#print axioms classify
end RealRestart.Spacing.PositionCap
