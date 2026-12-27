import LaunchLocalContrast

noncomputable section
namespace RealRestart.Launch
open Junction Optical.Taper
variable {b c K X : ℝ}
set_option maxHeartbeats 1600000

/-- The explicit one-parameter separation. For fixed b,c in the interior
the number of nondegenerate strictly suboptimal wells grows at least as
K^(1/12) along X=K^(-1/3). All global counts in the capped class are bounded. -/
theorem regularCurve (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (xp:0<X) (geom:K*X^3=1) (size:10^630<K*(b*c)^12) :
    (∀n:ℕ,At K b c (fun d e=>d≤X ∧ e≤X) GlobalRates n →
        b*c*(n:ℝ)^4≤10^87*(b*c+1)) ∧
      ∃m:ℕ,1≤m ∧ K*(b*c)^6≤10^414*(m:ℝ)^12 ∧ RegularLosing b c K X m:=by
  have k:0<K:=zero_lt_one.trans_le kp
  have p:=mul_pos bp cp
  have c₀:=bcCap bp cp unit
  have low:10^96*X<(b*c)^4:=by
    by_contra! g
    have h:(b*c)^12≤(10^96*X)^3:=by
      simpa only [←pow_mul] using pow_le_pow_left₀ (by positivity) g 3
    have u:=mul_le_mul_of_nonneg_left h k.le
    have w:K*(10^96*X)^3=(10:ℝ)^288:=
      calc K*(10^96*X)^3 = 10^288*(K*X^3) := by rw [mul_pow,←pow_mul,mul_left_comm]
           _ = _ := by rw [geom,mul_one]
    rw [w] at u
    exact ((pow_le_pow_right₀ (show (1:ℝ)≤10 by norm_num) (show 288≤630 by decide)).trans_lt size).not_ge u
  have x1:X≤1:=by linarith [pow_le_one₀ p.le c₀ (n:=4)]
  have cost:(K*(b*c)^2*X^2)^3=K*(b*c)^6:=
    calc (K*(b*c)^2*X^2)^3 = (K*X^3)^2*(K*(b*c)^6) := by ring
         _ = _ := by rw [geom,one_pow,one_mul]
  have big:10^210<K*(b*c)^2*X^2:=by
    by_contra! g
    have h:=pow_le_pow_left₀ (by positivity) g 3
    rw [cost,←pow_mul] at h
    have u:=mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p.le c₀ (show 6≤12 by decide)) k.le
    exact size.not_ge (u.trans h)
  obtain ⟨m,i,q,h⟩:=regularWells kp bp cp unit xp x1 low big
  refine ⟨?_,m,i,?_,h⟩
  · intro n t
    obtain ⟨d,e,f,l,_,_,_,g,o⟩:=atUpper (L₁:=X) (L₂:=X) (fun _ _ v=>v) n t
    obtain ⟨_,_,_,dp,ep⟩:=g.lengths
    have u:=jointMono dp ep f l
    rw [show joint X X=X^3 by unfold joint;rw [max_self];ring] at u
    have y:=mul_le_mul_of_nonneg_left u k.le
    linarith [fixedJoint g o]
  have h₀:=pow_le_pow_left₀ (by positivity) q 3
  rw [cost,mul_pow (10^138:ℝ),←pow_mul,←pow_mul] at h₀
  exact h₀

#print axioms regularCurve
end RealRestart.Launch

