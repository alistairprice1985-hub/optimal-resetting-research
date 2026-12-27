import CoreTailFinite
import CoreHardEdge

/-!
The large-m scales require no numerical root bounds beyond one degree-11
sign check. The tilt correction here is weakened uniformly to one percent.
-/
noncomputable section
open Real Polynomial ResetSpanCheck ResetSpanCheck.CoreTail
namespace BrownianSpan.ScaleProof

variable {m : ℕ} {η ν a B : ℝ}

theorem largeFloor (e : Endpoints m) (hm : 11 ≤ m) :
    99/100*e.ℓ ≤ floorNode e := by
  have mt : (11:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 2 ≤ m := by omega
  have small : tiltBound m ≤ 3/50 := by
    linarith only [tiltTimes h2, mul_le_mul_of_nonneg_left mt (tiltPositive h2).le]
  have prod := mul_le_mul small (largeFirst e hm) e.firstPos.le
    (show (0:ℝ) ≤ 3/50 by norm_num)
  have adj : tiltBound m*e.ℓ/π ≤ 1/100 := by
    apply (div_le_iff₀ pi_pos).mpr
    linarith only [prod,pi_gt_d2]
  unfold floorNode
  rw [mul_comm (99/100)]
  exact mul_le_mul_of_nonneg_left (by linarith only [adj]) e.firstPos.le

theorem largeRows (e : Endpoints m) (hm : 11 ≤ m)
    (prev : IsLeast (rootSet (lagOne (m-1))) η)
    (ap : 0 < a) (np : 0 < ν) (small : a ≤ η) (span : B/a ≤ e.b/floorNode e)
    (freq : ν ≤ tiltBound (m-1)) :
    Rows (34/25*ν*B) (34/25*ν*a) := by
  have h2 : 2 ≤ m := by omega
  have hmp : 2 ≤ m-1 := by omega
  have he : e.b ≤ 4*((m-1:ℕ):ℝ) := by
    apply le_of_lt
    apply lagOneBound hmp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact e.old.1
  have nub := tiltCap hmp np.le freq he
  have small' : a ≤ 6/5*e.ℓ := small.trans (Sturm.hardEdge hm e prev).le
  have mp : (10:ℝ) ≤ ((m-1:ℕ):ℝ) := by exact_mod_cast (show 10 ≤ m-1 by omega)
  have nv : ν ≤ 33/500 := by
    linarith only [freq,tiltTimes hmp,
      mul_le_mul_of_nonneg_left mp (tiltPositive hmp).le]
  have a1 : a ≤ 1 := by linarith only [small',largeFirst e hm]
  have hp := floorPos e h2
  have rel := (div_le_div_iff₀ ap hp).mp span
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · apply le_of_mul_le_mul_right _ hp
    have q := mul_le_mul_of_nonneg_right nub ap.le
    linarith only [mul_le_mul_of_nonneg_left rel np.le,q,small',largeFloor e hm,e.firstPos]
  · linarith only [mul_le_mul_of_nonneg_left a1 np.le,nv]

end BrownianSpan.ScaleProof
