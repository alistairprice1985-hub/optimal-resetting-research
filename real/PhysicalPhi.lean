import PhysicalLog

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

theorem quartic (kp : 1≤K) (l : 0≤x) :
    (K ^ (1/4:ℝ)*Real.sqrt x)^4=K*x^2:=by
  rw [mul_pow,←Real.rpow_mul_natCast (by linarith : 0≤K),show (1/4:ℝ)*(4:ℕ)=1 by norm_num,
    Real.rpow_one,show Real.sqrt x^4=(Real.sqrt x^2)^2 by ring,Real.sq_sqrt l]

theorem bridgeFourth (p : 0≤x) :
    1+x^4≤(1+x)^4 ∧ (1+x)^4≤8*(1+x^4):=by
  constructor
  · nlinarith [show 0≤x^3 by positivity,sq_nonneg x]
  have s : 0≤(x-1)^2*(7*x^2+10*x+7):=by positivity
  linarith

theorem scorePhi (kp : 1≤K) (s : Index K L₁ L₂ u k) :
    1≤Phi K L₁ L₂ ∧ score K u k≤16*(Phi K L₁ L₂)^4 ∧ (Phi K L₁ L₂)^4≤32*score K u k:=by
  have z:=s.pos
  have h:=indexLog kp s
  have l : 0≤scaleLog K L₁ L₂:=by
    have : 0≤u*(1+(k:ℝ)):=by positivity
    linarith
  have p : 0≤K:=by linarith
  have a : 0≤K ^ (1/4:ℝ)*Real.sqrt (scaleLog K L₁ L₂):=by positivity
  have i:=bridgeFourth a
  rw [quartic kp l] at i
  have b:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h.1 2) p
  have c:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ l h.2 2) p
  unfold Phi score
  refine ⟨by linarith,?_,?_⟩ <;> linarith

theorem unquartic (ha : 0≤y) (h : x^4≤y^4) : x≤y:=by
  by_contra! w
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ w ha (by decide))
#print axioms scorePhi
end RealRestart
