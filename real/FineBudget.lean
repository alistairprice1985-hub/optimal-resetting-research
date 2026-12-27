import FineSides
import FineRise

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem tinyCost (i : 2≤p) (v : (n:ℝ)≤Real.exp p) :
    10^50*scale p*(n:ℝ)≤1 := by
  have e:0<scale p:=Real.exp_pos _
  have r:=Real.add_one_le_exp 1
  have a : (10:ℝ)^50≤Real.exp 200:=by
    have k:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show 2≤Real.exp 1 by linarith) 200
    rw [←Real.exp_nat_mul] at k
    norm_num at k
    linarith
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right a e.le) v
    (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le e.le))
  have ip : (2:ℝ)≤p:=by exact_mod_cast i
  rw [scale,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
  linarith

theorem logTwo : (1:ℝ)/2≤Real.log 2 := by
  have r:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at r
  linarith

theorem room (h : 8000*p≤n) : 1≤(2:ℝ)^n*(scale p)^30 := by
  have q : (8000:ℝ)*p≤n:= by exact_mod_cast h
  rw [show (2:ℝ)^n=Real.exp (n*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],scale,
    ←Real.exp_nat_mul,←Real.exp_add,Real.one_le_exp_iff]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg (α:=ℝ) n),
    show 0≤(p:ℝ) by positivity]

theorem budget (i : 2≤p) (v : (n:ℝ)≤Real.exp p) (h : 8000*p≤n) (f : k≤n) :
    Budget n k (scale p) := by
  have r:2≤n:=by omega
  exact ⟨Real.exp_pos _,by exact_mod_cast r,f,tinyCost i v,room h⟩

theorem below (hp:0<p) (i:ℕ) (j : 3840*(p:ℝ)≤n*shrink p^i) :
    node (shrink p) i ^ n ≤ scale p ^ 30 := by
  have t:=pow_le_one₀ (shrinkPos p).le (shrinkLt hp).le (n:=i)
  have c : 1-shrink p^i ≤ Real.exp (-(shrink p^i)) := by
    linarith [Real.add_one_le_exp (-(shrink p^i))]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr t) c n).trans
  rw [scale,←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith
#print axioms budget
#print axioms below

end Spacing

end RealRestart
