import FineTail
import FineFactor

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

def shrink (p:ℕ) := Real.exp (-((p:ℝ)⁻¹))

theorem shrinkPos (p:ℕ) : 0<shrink p := Real.exp_pos _

theorem shrinkLt (hp : 0<p) : shrink p<1 := by
  unfold shrink
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem shrinkPower (p i:ℕ) : shrink p^i=Real.exp (-(i:ℝ)/(p:ℝ)) := by
  rw [shrink,←Real.exp_nat_mul,show (i:ℝ) * -((p:ℝ)⁻¹) = -(i:ℝ)/(p:ℝ) by ring]

theorem shrinkBound (hp : 0<p) (i:ℕ) :
    (i:ℝ)≤(1-shrink p^i)*((p:ℝ)+(i:ℝ)) := by
  have p₀:0<(p:ℝ):=by positivity
  rw [shrinkPower,neg_div,Real.exp_neg]
  have j:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((i:ℝ)/p)) p₀.le
  rw [add_mul,div_mul_cancel₀ _ p₀.ne'] at j
  have q:=mul_le_mul_of_nonneg_left j (inv_pos.mpr (Real.exp_pos ((i:ℝ)/p))).le
  rw [←mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne'] at q
  linarith

theorem half (hp:0<p) : shrink p^p ≤ 1/2 := by
  have t:=shrinkBound hp p
  apply (mul_le_mul_iff_left₀ (show 0<(p:ℝ) by positivity)).mp
  nlinarith

theorem indexStep (p n:ℕ) :
    (((p+n+1).choose (n+1)):ℝ)*((n:ℝ)+1)=
      ((p+n).choose n:ℝ)*((p:ℝ)+(n:ℝ)+1) := by
  have h:=congrArg (fun i:ℕ=>(i:ℝ)) (Nat.add_one_mul_choose_eq (p+n) n)
  push_cast at h
  linarith

theorem crude (hp:0<p) (n:ℕ) :
    1≤tail (shrink p) n *((p+n).choose n:ℝ) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    have v : (0:ℝ)<n+1:=by positivity
    have l:=mul_le_mul_of_nonneg_left (shrinkBound hp (n+1))
      (mul_nonneg (tailPos (shrinkPos _) (shrinkLt hp) n).le
      (show 0≤((p+n).choose n:ℝ) by positivity))
    push_cast at l
    rw [tail,←Nat.add_assoc]
    apply (mul_le_mul_iff_left₀ v).mp
    rw [mul_assoc _ (((p+n+1).choose (n+1)):ℝ),indexStep]
    nlinarith only [mul_le_mul_of_nonneg_right ih v.le, l]

theorem productLower (hp:0<p) (n:ℕ) :
    1 ≤ tail (shrink p) n * (2:ℝ)^(4*p) := by
  have c : ((p+p).choose p:ℝ)≤2^(p+p) := by exact_mod_cast Nat.choose_le_two_pow (p+p) p
  have pp:=tailPos (shrinkPos _) (shrinkLt hp) p
  have r:=le_trans (crude hp p) (mul_le_mul_of_nonneg_left c pp.le)
  have q:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) r 2
  rw [one_pow,mul_pow,←pow_mul,show (p+p)*2=4*p by omega] at q
  exact q.trans (mul_le_mul_of_nonneg_right (tailBound (shrinkPos _) (shrinkLt hp)
    (half hp) n) (by positivity))
#print axioms productLower

end Spacing

end RealRestart
