import PositionCapProvision

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


open Junction Optical.Taper.Fixed Switches.Brownian
variable {m : ℕ} {w₀ H X Y : ℝ}

theorem frameCost (zp:0<z) (zu:z≤1) (xp:1≤x) (yp:1≤y)
    (h:z^12*(x-1)^4≤10^212*y^4) :
    z^64*x≤10^64*y:=by
  have v:z^3*(x-1)≤10^53*y:=by
    apply unquartic (by have :=zero_lt_one.trans_le yp;positivity)
    rw [mul_pow,←pow_mul,show 3*4=12 by decide,mul_pow,←pow_mul,show 53*4=212 by decide]
    exact h
  have t:z^3≤1:=pow_le_one₀ zp.le zu
  have u:z^64≤z^3:=pow_le_pow_of_le_one zp.le zu (by decide)
  linarith only [mul_le_mul_of_nonneg_right u (zero_le_one.trans xp),v,t,yp]

theorem paysWeight (zp:0<z) (zu:z≤1) (qp:0<q) (bound:x≤10/z^2*(1+q))
    (big:10^64<z^64*x) : 1≤z^5*(1+q):=by
  have t:z^62≤z^5:=pow_le_pow_of_le_one zp.le zu (by decide)
  have lo:z^64*x≤10*(z^5*(1+q)):=calc
    _≤z^64*(10/z^2*(1+q)):=mul_le_mul_of_nonneg_left bound (by positivity)
    _=10*(z^62*(1+q)):=by field_simp
    _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (by positivity))
      (by norm_num)
  linarith only [big,lo]

theorem frameLog (yp:0<y) (qp:0<q) (pay:1≤z^5*(1+q)) (price:z^5*y≤q) :
    1+Real.log y≤3*(1+Real.log (1+q)):=by
  have cap:y≤(1+q)^2:=calc
    y=1*y:=by ring
    _≤(z^5*(1+q))*y:=mul_le_mul_of_nonneg_right pay yp.le
    _=(z^5*y)*(1+q):=by ring
    _≤(1+q)*(1+q):=mul_le_mul_of_nonneg_right (price.trans (by linarith)) (by positivity)
    _=(1+q)^2:=by ring
  have h:=Real.log_le_log yp cap
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_nonneg (show 1≤1+q by linarith)]

/-- Either a singleton pays for the fixed-junction scale or a frame is
    available at an even dimension whose logarithm fits the precision
    budget. The weight is c alone whenever the shorter arm has length at
    most b. -/
theorem frame (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) :
    (limitingWeight b c L₁ L₂)^64*fixedScale K b c L₁ L₂≤10^64 ∨
    ∃n:ℕ, 2≤n ∧ Even n ∧
      (limitingWeight b c L₁ L₂)^64*fixedScale K b c L₁ L₂≤10^64*(n:ℝ) ∧
      1+Real.log n≤3*(1+Real.log (1+budget K b c L₁ L₂)) ∧
      ∃rev:Bool,Frame Switches.Brownian.exp rev n b c L₁ L₂ K:=by
  let x:=fixedScale K b c L₁ L₂
  let z:=limitingWeight b c L₁ L₂
  have xp:1≤x:=(lowerOne kp bp cp l.le r.le).1
  obtain ⟨zp,w,u⟩:=weight bp cp unit L₁ L₂
  have zu:z≤1:=w.trans u
  by_cases small:z^64*x≤10^64
  · exact .inl small
  have qp:=budget_pos kp bp cp l r
  have pays:=paysWeight zp zu qp (weight_poly kp bp cp unit l r) (lt_of_not_ge small)
  rcases provision kp bp cp unit l r with low|⟨m,i,p,price,f⟩
  · left
    have h:=frameCost zp zu xp (le_refl (1:ℝ)) (by simpa using low)
    simpa using h
  have dim:2≤2*m:=by omega
  have pos:0<((2*m:ℕ):ℝ):=by exact_mod_cast (show 0<2*m by omega)
  refine .inr ⟨2*m,dim,⟨m,by omega⟩,?_,?_,f⟩
  · have h:=frameCost zp zu xp (by exact_mod_cast i) p
    exact h.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show m≤2*m by omega)) (by norm_num))
  exact frameLog pos qp pays (allowance_use bp cp unit price)

#print axioms frame
end RealRestart.Spacing.PositionCap
