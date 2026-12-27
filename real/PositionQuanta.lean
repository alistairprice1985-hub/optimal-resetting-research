import PositionCapScale
import FineBudget

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem largeFund (qt:2≤q) (ik:1≤k) (cash:q^(100*k)≤1+x) :
    10^10*(4096000*q)^(2*k)≤x:=by
  have qp : 1≤q:=by linarith
  have a:4096000*q≤q^23:=by
    rw [pow_succ]
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) qt 22
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b:(4096000*q)^(2*k)≤q^(46*k):=by
    rw [show 46*k=23*(2*k) by omega,pow_mul q]
    exact pow_le_pow_left₀ (by linarith) a _
  have c:2*10^10≤q^(54*k):=by
    apply le_trans _ (pow_le_pow_right₀ qp (show 54≤54*k by omega))
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) qt 54)
  have m:=mul_le_mul c b (by positivity) (by positivity)
  rw [←pow_add,show 54*k+46*k=100*k by omega] at m
  have e:1≤(4096000*q)^(2*k):=one_le_pow₀ (by linarith)
  linarith

theorem ladder (qt:2≤q) (xp:0<x) :
    ∃ k:ℕ,1≤k ∧ 1+(1+Real.log (1+x))/Real.log q≤210*(k:ℝ) ∧
      (k=1 ∨ 10^10*(4096000*q)^(2*k)≤x):=by
  have lp:=Real.log_pos (show 1<q by linarith)
  have h:1/2≤Real.log q:=logTwo.trans (Real.log_le_log (by norm_num) qt)
  have p:0≤Real.log (1+x):=Real.log_nonneg (by linarith)
  let k:=⌊Real.log (1+x)/(100*Real.log q)⌋₊
  have l:(k:ℝ)≤Real.log (1+x)/(100*Real.log q):=Nat.floor_le (by positivity)
  have u:Real.log (1+x)/(100*Real.log q)<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have q₁:= (div_lt_iff₀ (by positivity : 0<100*Real.log q)).mp u
  by_cases z:1≤k
  · refine ⟨k,z,?_,.inr (largeFund qt z ?_)⟩
    · rw [add_comm 1,←le_sub_iff_add_le, div_le_iff₀ lp]
      have m:1≤(k:ℝ):=by exact_mod_cast z
      linarith [le_mul_of_one_le_left lp.le m]
    · apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).mp
      rw [Real.log_pow]
      push_cast
      linarith [(le_div_iff₀ (by positivity : 0<100*Real.log q)).mp l]
  rw [show k=0 by omega,Nat.cast_zero] at q₁
  refine ⟨1,le_rfl,?_,.inl rfl⟩
  rw [Nat.cast_one,add_comm 1,←le_sub_iff_add_le, div_le_iff₀ lp]
  linarith

#print axioms ladder

end RealRestart.Spacing.PositionBase
