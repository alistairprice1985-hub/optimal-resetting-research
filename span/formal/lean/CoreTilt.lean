import CoreThree

/-! Tilted moment identities for contact orders through eight. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.ExpBound

variable {s : Finset ℝ} {p : ℝ → ℝ} {l w : ℝ} {n : ℕ}

set_option maxHeartbeats 1200000

theorem weightEq (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1) :
    w * (l+1) = 1 := by
  have z := e.base
  unfold miss at z
  rw [hw]
  linarith only [z]

theorem mu0 (_hl : 0 < l) (_e : Van (miss l (F s p)) 1 n) (_hw : w = 1-F s p 1)
    (_k : 0 ≤ n) : moment s p 0 1 = 1 * F s p 1 := by simp

theorem d3 (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (miss l (F s p)))) =
    fun x => -((l+x^2)*moment s p 3 x - 6*x*moment s p 2 x + 6*moment s p 1 x) := by
  rw [miss_third]
  funext x
  ring

theorem d4 (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (deriv (miss l (F s p))))) =
    fun x => ((l+x^2)*moment s p 4 x - 8*x*moment s p 3 x + 12*moment s p 2 x) := by
  rw [d3]
  funext x
  have dx := hasDerivAt_id' x
  have d := ((((dx.pow 2).const_add l).mul (momentDeriv s p 3 x)).sub
    ((dx.const_mul 6).mul (momentDeriv s p 2 x))).add
    ((momentDeriv s p 1 x).const_mul 6)
  convert d.neg.deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

theorem d5 (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (deriv (deriv (miss l (F s p)))))) =
    fun x => -((l+x^2)*moment s p 5 x - 10*x*moment s p 4 x + 20*moment s p 3 x) := by
  rw [d4]
  funext x
  have dx := hasDerivAt_id' x
  have d := ((((dx.pow 2).const_add l).mul (momentDeriv s p 4 x)).sub
    ((dx.const_mul 8).mul (momentDeriv s p 3 x))).add
    ((momentDeriv s p 2 x).const_mul 12)
  convert d.deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

theorem d6 (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (deriv (deriv (deriv (miss l (F s p))))))) =
    fun x => ((l+x^2)*moment s p 6 x - 12*x*moment s p 5 x + 30*moment s p 4 x) := by
  rw [d5]
  funext x
  have dx := hasDerivAt_id' x
  have d := ((((dx.pow 2).const_add l).mul (momentDeriv s p 5 x)).sub
    ((dx.const_mul 10).mul (momentDeriv s p 4 x))).add
    ((momentDeriv s p 3 x).const_mul 20)
  convert d.neg.deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

theorem d7 (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (miss l (F s p)))))))) =
    fun x => -((l+x^2)*moment s p 7 x - 14*x*moment s p 6 x + 42*moment s p 5 x) := by
  rw [d6]
  funext x
  have dx := hasDerivAt_id' x
  have d := ((((dx.pow 2).const_add l).mul (momentDeriv s p 6 x)).sub
    ((dx.const_mul 12).mul (momentDeriv s p 5 x))).add
    ((momentDeriv s p 4 x).const_mul 30)
  convert d.deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

theorem mu1 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 1 ≤ n) : moment s p 1 1 = (2*w) * F s p 1 := by
  have z := stationEq hl (show Van (miss l (F s p)) 1 1 by
    intro j hj; exact e j (hj.trans hk))
  rwa [one_mul,← hw] at z

theorem mu2 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 2 ≤ n) : moment s p 2 1 = ((-2)*w + 8*w^2) * F s p 1 := by
  have h := e 2 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,miss_second,one_pow] at h
  have re : (l+1)*moment s p 2 1 =
      4*moment s p 1 1 - 2*moment s p 0 1 := by
    rw [moment_zero]
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 2 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu1 hl e hw (by omega),mu0 hl e hw (by omega)]
      ring

theorem mu3 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 3 ≤ n) : moment s p 3 1 = ((-24)*w^2 + 48*w^3) * F s p 1 := by
  have h := e 3 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d3,one_pow] at h
  have re : (l+1)*moment s p 3 1 =
      6*moment s p 2 1 - 6*moment s p 1 1 := by
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 3 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu2 hl e hw (by omega),mu1 hl e hw (by omega)]
      ring

theorem mu4 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 4 ≤ n) : moment s p 4 1 = (24*w^2 + (-288)*w^3 + 384*w^4) * F s p 1 := by
  have h := e 4 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d4,one_pow] at h
  have re : (l+1)*moment s p 4 1 =
      8*moment s p 3 1 - 12*moment s p 2 1 := by
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 4 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu3 hl e hw (by omega),mu2 hl e hw (by omega)]
      ring

theorem mu5 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 5 ≤ n) : moment s p 5 1 = (720*w^3 + (-3840)*w^4 + 3840*w^5) * F s p 1 := by
  have h := e 5 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d5,one_pow] at h
  have re : (l+1)*moment s p 5 1 =
      10*moment s p 4 1 - 20*moment s p 3 1 := by
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 5 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu4 hl e hw (by omega),mu3 hl e hw (by omega)]
      ring

theorem mu6 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 6 ≤ n) : moment s p 6 1 = ((-720)*w^3 + 17280*w^4 + (-57600)*w^5 + 46080*w^6) * F s p 1 := by
  have h := e 6 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d6,one_pow] at h
  have re : (l+1)*moment s p 6 1 =
      12*moment s p 5 1 - 30*moment s p 4 1 := by
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 6 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu5 hl e hw (by omega),mu4 hl e hw (by omega)]
      ring

theorem mu7 (hl : 0 < l) (e : Van (miss l (F s p)) 1 n) (hw : w = 1-F s p 1)
    (hk : 7 ≤ n) : moment s p 7 1 = ((-40320)*w^4 + 403200*w^5 + (-967680)*w^6 + 645120*w^7) * F s p 1 := by
  have h := e 7 hk
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d7,one_pow] at h
  have re : (l+1)*moment s p 7 1 =
      14*moment s p 6 1 - 42*moment s p 5 1 := by
    linarith only [h]
  calc
    _ = w*((l+1)*moment s p 7 1) := by rw [←mul_assoc,weightEq e hw,one_mul]
    _ = _ := by
      rw [re,mu6 hl e hw (by omega),mu5 hl e hw (by omega)]
      ring

#print axioms mu7
end ResetSpanCheck.ExpBound
