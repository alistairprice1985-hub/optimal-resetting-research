import GapTaylor
import GapPhase

/-! Duhamel comparison by differentiating a single trigonometric expression. -/

noncomputable section
open Real Set
namespace BrownianSpan

private theorem duhamelDerivative {ν d U : ℝ} {f g h : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t) (t : ℝ) :
    HasDerivAt (fun t => ν^3 * U * (d*t - t^2/2) -
      (sin (ν*(d-t))*g t + ν*cos (ν*(d-t))*f t))
      (ν^3*U*(d-t) - sin (ν*(d-t)) * (h t + ν^2 * f t)) t := by
  have hc := ((hasDerivAt_id' t).const_sub d).const_mul ν
  have hs := hc.sin
  have hx := hc.cos
  have hr := (((hasDerivAt_id' t).const_mul d).sub
    ((hasDerivAt_pow 2 t).div_const 2)).const_mul (ν^3*U)
  convert hr.sub ((hs.mul (hg t)).add ((hx.const_mul ν).mul (hf t))) using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat]
  ring

theorem oscillator {ν d U : ℝ} {f g h : ℝ → ℝ}
    (hn : 0 < ν) (hd : 0 ≤ d) (hu : 0 ≤ U) (hp : ν*d ≤ π)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (h₀ : f 0 = 0) (h₁ : g 0 = 0)
    (force : ∀ t ∈ Icc 0 d, h t + ν^2*f t ≤ ν^2*U) :
    f d ≤ (ν*d)^2/2 * U := by
  have comp := incOn (duhamelDerivative (ν:=ν) (d:=d) (U:=U) hf hg) (by
    intro t ht
    have hx := sub_nonneg.mpr ht.2
    have ha : 0 ≤ ν*(d-t) := mul_nonneg hn.le hx
    have hb : ν*(d-t) ≤ π := (mul_le_mul_of_nonneg_left
      (sub_le_self d ht.1) hn.le).trans hp
    have hs := sin_nonneg_of_nonneg_of_le_pi ha hb
    rw [sub_nonneg]
    calc
      sin (ν*(d-t)) * (h t + ν^2*f t)
          ≤ sin (ν*(d-t)) * (ν^2*U) := mul_le_mul_of_nonneg_left (force t ht) hs
      _ ≤ ν*(d-t) * (ν^2*U) := mul_le_mul_of_nonneg_right (sin_le ha) (by positivity)
      _ = _ := by ring) hd
  simp only [h₀,h₁,sub_self,mul_zero,sin_zero,cos_zero,mul_one,zero_mul] at comp
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [comp]

theorem normalizationMargin {m : ℕ} (hm : 2 ≤ m) :
    (1:ℝ) < 1-amplitude m*cos (phase m)-taylorLoss m := by
  linarith only [phaseLoss hm,taylorLossSmall hm]

#print axioms oscillator
#print axioms normalizationMargin
end BrownianSpan
