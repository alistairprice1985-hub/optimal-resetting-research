import CoreTailTable
import CoreThree
import GapArray

noncomputable section
open Real Polynomial ResetSpanCheck.CoreTail
namespace BrownianSpan.ScaleProof

variable {m : ℕ} {η ν a B A b l f U V : ℝ}

theorem denominator (e : Endpoints m) (hm : 2 ≤ m)
    (pl : 0 < l) (hl : l ≤ e.ℓ) :
    l*(1-tiltBound m*l/(314/100)) ≤ floorNode e := by
  have h := tiltQuadratic (ν:=tiltBound m) (u:=e.u)
    hm (tiltPositive hm).le le_rfl (e.rightBound hm).le
    (hl.trans (e.firstSmall hm).le) hl e.ordered
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ pl.le
  exact sub_le_sub_left (div_le_div_of_nonneg_left (mul_pos (tiltPositive hm) pl).le
    (by norm_num) (show 314 / 100 ≤ π by linarith only [pi_gt_d2])) _

theorem scaleRow (e : Endpoints m) (hm : 2 ≤ m) (ap : 0 < a)
    (np : 0 < ν) (small : a ≤ η) (span : B/a ≤ e.b/floorNode e)
    (limits : η ≤ A ∧ e.b ≤ b ∧ l ≤ e.ℓ)
    (pl : 0 < l) (nf : ν ≤ f) (pu : 0 ≤ U)
    (hbig : 34/25*f*A*b ≤ U*(l*(1-tiltBound m*l/(314/100))))
    (hlittle : 34/25*f*A ≤ V) :
    34/25*ν*B ≤ U ∧ 34/25*ν*a ≤ V := by
  have nk : 0 < 34/25*ν := by positivity
  have pv : 0 < 34/25*f := nk.trans_le
    (mul_le_mul_of_nonneg_left nf (by norm_num))
  have sa := small.trans limits.1
  have ka : 34/25*ν*a ≤ 34/25*f*A :=
    mul_le_mul (mul_le_mul_of_nonneg_left nf (by norm_num)) sa ap.le pv.le
  refine ⟨?_,ka.trans hlittle⟩
  have hp := floorPos e hm
  have ratio := (div_le_div_iff₀ ap hp).mp span
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 34/25*ν * (B*floorNode e) := by ring
    _ ≤ 34/25*ν*(e.b*a) := mul_le_mul_of_nonneg_left ratio nk.le
    _ = (34/25*ν*a)*e.b := by ring
    _ ≤ 34/25*f*A*b := mul_le_mul ka limits.2.1 e.oldPos.le (mul_pos pv (ap.trans_le sa)).le
    _ ≤ U*(l*(1-tiltBound m*l/(314/100))) := hbig
    _ ≤ _ := mul_le_mul_of_nonneg_left (denominator e hm pl limits.2.2) pu


/-- The two sharper frequency bounds are needed only for m = 4,5. -/
def FrequencyCap (m : ℕ) (ν : ℝ) : Prop :=
  if m = 4 then ν ≤ 155/1000 else
  if m = 5 then ν ≤ 125/1000 else ν ≤ tiltBound (m-1)

set_option maxHeartbeats 1500000 in
theorem finiteRows (e : Endpoints m) (hm : 4 ≤ m) (hm' : m ≤ 10)
    (prev : IsLeast (rootSet (lagOne (m-1))) η)
    (ap : 0 < a) (np : 0 < ν) (small : a ≤ η) (span : B/a ≤ e.b/floorNode e)
    (freq : FrequencyCap m ν) :
    Rows (34/25*ν*B) (34/25*ν*a) := by
  have cases' : m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have upper : ν ≤ 155/1000 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inl ?_)
    exact scaleRow e (by decide) ap np small span (table4 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ 125/1000 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inl ?_)
    exact scaleRow e (by decide) ap np small span (table5 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ 132/1000 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inr ?_)
    exact scaleRow e (by decide) ap np small span (table6 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ 110/1000 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inr ?_)
    exact scaleRow e (by decide) ap np small span (table7 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ (33/50)/7 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inr ?_)
    exact scaleRow e (by decide) ap np small span (table8 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ 825/10000 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inr ?_)
    exact scaleRow e (by decide) ap np small span (table9 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)
  · have upper : ν ≤ (33/50)/9 := by norm_num [FrequencyCap,tiltBound] at freq ⊢; exact freq
    refine Or.inr (Or.inr ?_)
    exact scaleRow e (by decide) ap np small span (table10 e prev)
      (by norm_num) upper (by norm_num) (by norm_num [tiltBound]) (by norm_num)

#print axioms finiteRows
end BrownianSpan.ScaleProof
