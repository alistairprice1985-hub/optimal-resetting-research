import CoreIntegralGain
import GapAtRate

/-! From contact orders of the mean time to exact quadrature. -/
noncomputable section
open Set Real Polynomial MeasureTheory
namespace BrownianSpan.Layout
variable {n m : ℕ} {d : Layout n} {c : ℝ} {U W : ℝ → ℝ}

theorem ExactTest.add (u : d.ExactTest c U) (w : d.ExactTest c W) :
    d.ExactTest c (fun t => U t + W t) := by
  refine ⟨u.int.add w.int,?_⟩
  simp only [mul_add,Finset.sum_add_distrib]
  rw [integral_add (d.clippedInt u.int) (d.clippedInt w.int),u.quad,w.quad]

theorem ExactTest.const_mul (u : d.ExactTest c U) (b : ℝ) :
    d.ExactTest c (fun t => b*U t) := by
  refine ⟨u.int.const_mul b,?_⟩
  have e (t : ℝ) : d.clipped t * (b*U t) = b*(d.clipped t * U t) := by ring
  simp only [e]
  rw [integral_const_mul,u.quad,←mul_assoc,mul_comm b c,mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sourceTest (d : Layout n) (hc : 0 < c)
    (h : ∀ k < 2*m, iteratedDeriv k (d.excess c) 1 = 0)
    (P : ℝ[X]) (hd : P.natDegree < 2*m) : d.ExactTest c (source P) := by
  obtain ⟨ν,hν,rfl⟩ := frequency hc
  have hp := d.potentialExact ν (d.annihilatesOfJets ν (m:=m)
    (d.excessJets hν zero_lt_one h)) P hd
  refine ⟨sourceInt P,?_⟩
  rw [d.clippedSum (sourceInt P)]
  have step : ν^2 * (∑ i, d.p i * ∫ t in Ioi 0, min t (d.x i) * source P t) -
      ∑ i, d.p i * source P (d.x i) = 0 := by
    refine Eq.trans ?_ hp
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [truncIntegral (d.pos i)]
    simp only [truncIntegrand,source]
    ring
  rw [←sub_eq_zero.mp step]
  field_simp

theorem clippedStretch (d : Layout n) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (d.stretch hs).clipped (s*t) = s*d.clipped t := by
  simp only [clipped,stretch,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_min_of_nonneg _ _ hs.le]
  ring

theorem ExactTest.unstretch {s : ℝ} (hs : 0 < s)
    (u : (d.stretch hs).ExactTest (s^2*c) U) :
    d.ExactTest c (fun t => U (s*t)) := by
  constructor
  · rw [integrableOn_Ioi_comp_mul_left_iff U 0 hs,mul_zero]
    exact u.int
  · have h := integral_comp_mul_left_Ioi
      (fun t => (d.stretch hs).clipped t * U t) 0 hs
    simp only [mul_zero,d.clippedStretch hs,mul_assoc,smul_eq_mul] at h
    rw [integral_const_mul,u.quad] at h
    apply mul_left_cancel₀ hs.ne'
    rw [h]
    simp only [stretch]
    field_simp

theorem rateTest (d : Layout n) {s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (he : d.time s = c)
    (h : ∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k d.time s = 0)
    (P : ℝ[X]) (hd : P.natDegree < 2*m) :
    d.ExactTest c (fun t => source P (s*t)) := by
  apply ExactTest.unstretch hs
  apply (d.stretch hs).sourceTest (m:=m) (by positivity) _ _ hd
  intro k hk
  cases k with
  | zero => simp [excess,stretchTime,he]
  | succ k =>
    unfold excess
    rw [iteratedDeriv_const_add (Nat.succ_pos _),stretchJet,
      h _ (Nat.succ_pos _) hk,mul_zero,mul_zero]

#print axioms sourceTest
#print axioms rateTest
end BrownianSpan.Layout
