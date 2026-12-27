import FineBudget
import PositionCapScale

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem pairPrice (xp:0<x) (ep:0<ε) (em:ε≤1) (tp:1≤t)
    (trim:1-Real.log ε≤t*(1+Real.log (1+x))) :
    1-Real.log ε≤10^8*t ∨
    ∃N j:ℕ,65536≤j ∧ 10*j≤N ∧ ε*2^j≤1 ∧ (10:ℝ)^16*2^N≤x ∧
      (1-Real.log ε)*(1+Real.log (1+x))≤600*t*((N:ℝ)+1)*(j+1:ℝ):=by
  have z:0<t:=by linarith
  have s:0≤-Real.log ε:=neg_nonneg.mpr (Real.log_nonpos ep.le em)
  let j:=⌊-Real.log ε/(100*t)⌋₊
  let N:=⌊Real.log (1+x)/4⌋₊
  have v:=Real.log_pos (show 1<1+x by linarith)
  have a:100*t*j≤-Real.log ε:=by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have b:-Real.log ε<((j:ℝ)+1)*(100*t):=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have c:(N:ℝ)*4≤Real.log (1+x):=
    (le_div_iff₀ (by norm_num)).mp (Nat.floor_le (by positivity))
  have d:Real.log (1+x)<((N:ℝ)+1)*4:=
    (div_lt_iff₀ (by norm_num)).mp (Nat.lt_floor_add_one _)
  by_cases low:1-Real.log ε≤10^8*t
  · exact Or.inl low
  have f:10^8<1+Real.log (1+x):=by
    apply (mul_lt_mul_iff_right₀ z).mp
    linarith
  have jp:65536≤j:=by
    by_contra! l
    have h:(j:ℝ)≤65536:=by exact_mod_cast l.le
    linarith [mul_le_mul_of_nonneg_left h z.le]
  have cap:(j:ℝ)*100≤1+Real.log (1+x):=by
    apply (mul_le_mul_iff_right₀ z).mp
    linarith
  refine .inr ⟨N,j,jp,?_,?_,?_,?_⟩
  · have h:(10:ℝ)*j≤N:=by linarith
    exact_mod_cast h
  · apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_one,Real.log_mul ep.ne' (by positivity),Real.log_pow]
    have h:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_right tp (Nat.cast_nonneg (α:=ℝ) j)]
  · have h:(10:ℝ)^16*2^N*2≤1+x:=by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity)
        (by positivity),Real.log_pow,Real.log_pow]
      push_cast
      have w:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
        mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) N)]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=N)]
  · have left:1-Real.log ε≤101*t*((j:ℝ)+1):=by
      linarith [mul_nonneg z.le (Nat.cast_nonneg (α:=ℝ) j)]
    have right:1+Real.log (1+x)≤5*((N:ℝ)+1):=by linarith
    have u:=(mul_le_mul left right (by linarith : 0≤1+Real.log (1+x)) (by positivity))
    linarith [show 0≤t*((j:ℝ)+1)*((N:ℝ)+1) by positivity]
#print axioms pairPrice

end RealRestart.Spacing.PositionBase
