import FineBudget

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem slowLog (b:(10:ℝ)^15≤n) :
    2*(1+Real.log n) ≤ (n:ℝ)/65536 := by
  have np : 0<(n:ℝ):=by linarith
  let y:=Real.sqrt n
  have q:y^2=n:=Real.sq_sqrt np.le
  have l:0<y:=Real.sqrt_pos.2 np
  have u:262144≤y:=by
    by_contra! h
    nlinarith
  have i:=Real.log_le_sub_one_of_pos l
  have a:=Real.log_pow y 2
  rw [q] at a
  push_cast at a
  nlinarith [mul_le_mul_of_nonneg_left u l.le]

theorem chooseP (b:(10:ℝ)^15≤n) (h:4000*(1+Real.log n)≤1-Real.log ε)
    (ep:0<ε) :
    ∃ p:ℕ, 2≤p ∧ (n:ℝ)≤Real.exp p ∧ 65536*p≤n ∧ ε≤scale p^13 ∧
      (p:ℝ)≤1-Real.log ε ∧
        (1-Real.log ε ≤4000*p ∨ (n:ℝ)≤131072*p) := by
  let X:=min ((1-Real.log ε)/2000) ((n:ℝ)/65536)
  have m:2*(1+Real.log n) ≤ X:=le_min (by linarith) (slowLog b)
  let p:=⌊X⌋₊
  have sn : 1≤Real.log n:=by
    have g:=Real.log_le_log (by norm_num : (0:ℝ)<2^2)
      (show (2:ℝ)^2≤n by linarith)
    rw [Real.log_pow] at g
    push_cast at g
    linarith [logTwo]
  have a:(p:ℝ)≤X:=Nat.floor_le (by linarith)
  have c:X<(p:ℝ)+1:=Nat.lt_floor_add_one X
  have pl:(2:ℝ)≤p:=by linarith
  have np : 0<(n:ℝ):=by linarith
  obtain ⟨l,r⟩:=le_min_iff.mp a
  refine ⟨p,by exact_mod_cast pl,(Real.log_le_iff_le_exp np).mp (by linarith),
    by exact_mod_cast (show (65536:ℝ)*p≤n by linarith),?_,by linarith,?_⟩
  · rw [scale,←Real.exp_nat_mul,←Real.log_le_iff_le_exp ep]
    push_cast
    linarith
  · rcases min_choice ((1-Real.log ε)/2000) ((n:ℝ)/65536) with f|f
    · left;change X=_ at f;linarith
    · right;change X=_ at f;linarith
#print axioms chooseP

end Spacing

end RealRestart
