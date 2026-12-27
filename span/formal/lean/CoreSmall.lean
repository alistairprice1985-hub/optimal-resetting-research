import CoreMinorOne
import CoreMinorTwo
import CoreMinorThree
import CoreMinorFour

/-! Small-size frequency bounds. The order constraints are on the fast
contact alone, for a finite probability law of any support size. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck
open ExpBound

variable {s : Finset ℝ} {p : ℝ → ℝ} {ν w r : ℝ} {n : ℕ}

theorem reverseWeight (np : 0 < ν) (rp : 0 < r) (e : Van (miss (ν^2) (F s p)) 1 n)
    (hw : w = 1 - F s p 1) :
    1/(r^2+1) < w ↔ ν < r := by
  have k := weightEq e hw
  have h : w = 1/(ν^2+1) :=
    (eq_div_iff (by positivity : ν^2+1 ≠ 0)).mpr k
  rw [h, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro a
  · by_contra! b
    nlinarith only [a,pow_le_pow_left₀ rp.le b 2]
  · nlinarith only [mul_pos (sub_pos.mpr a) (add_pos np rp)]

theorem Law.freqTwo (u : Law s p) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 n) (hn : 3 ≤ n) : ν < 47/200 := by
  have h := u.stationaryLower (by norm_num : (0:ℝ)<1) (pow_pos np 2)
    (show Van (miss (ν^2) (F s p)) 1 1 by intro k hk; exact e k (by omega))
  let w := 1-F s p 1
  apply (reverseWeight np (by norm_num : (0:ℝ)<47/200) e (rfl : w = _)).mp
  by_contra! b
  have u0 : 3/4 ≤ w := by unfold w; linarith only [h.1]
  rcases le_total w (4/5) with sm | lg
  · exact test0 u (pow_pos np 2) e rfl hn u0 sm
  · exact test1 u (pow_pos np 2) e rfl hn lg (by norm_num at b; exact b)

theorem Law.freqThree (u : Law s p) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 n) (hn : 5 ≤ n) : ν < 31/200 := by
  let w := 1-F s p 1
  have h := (reverseWeight np (by norm_num : (0:ℝ)<47/200) e (rfl : w = _)).mpr
    (u.freqTwo np e (by omega))
  apply (reverseWeight np (by norm_num : (0:ℝ)<31/200) e (rfl : w = _)).mp
  by_contra! b
  norm_num at h b
  exact test2 u (pow_pos np 2) e rfl hn h.le b

theorem Law.freqFour (u : Law s p) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 n) (hn : 7 ≤ n) : ν < 1/8 := by
  let w := 1-F s p 1
  have h := (reverseWeight np (by norm_num : (0:ℝ)<31/200) e (rfl : w = _)).mpr
    (u.freqThree np e (by omega))
  apply (reverseWeight np (by norm_num : (0:ℝ)<1/8) e (rfl : w = _)).mp
  by_contra! b
  norm_num at h b
  exact test3 u (pow_pos np 2) e rfl hn h.le b

#print axioms Law.freqTwo
#print axioms Law.freqThree
#print axioms Law.freqFour
end ResetSpanCheck
