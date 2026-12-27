import FineLengths

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000


variable {d e q b c S:ℝ} {w v z:ℝ→ℝ} {f:ℝ→ℝ}


/-- Uniform large relative rise q ≥ 2, with the physical lengths
truncated at one start-to-target distance. -/
def largeScale (K d e q:ℝ):=1+Real.log (1+stock K d e)/Real.log q

theorem exponentChoice (kp:1≤K) (qt:2≤q) :
    ∃k:ℕ, stock K L₁ L₂≤q^k ∧ (k:ℝ)+24 ≤ 25*largeScale K L₁ L₂ q:=by
  have kn:0≤K:=by linarith
  have v:0≤stock K L₁ L₂:=by unfold stock;positivity
  have l:=Real.log_pos (show 1<q by linarith)
  let y:=Real.log (1+stock K L₁ L₂)/Real.log q
  have u:0≤y:=div_nonneg (Real.log_nonneg (by linarith)) l.le
  let k:=⌈y⌉₊
  have h:y≤(k:ℝ):=Nat.le_ceil _
  have t:(k:ℝ)<y+1:=Nat.ceil_lt_add_one u
  refine ⟨k,?_,?_⟩
  · apply le_trans (show stock K L₁ L₂≤1+stock K L₁ L₂ by linarith)
    have :0<q:=by linarith
    apply (Real.log_le_log_iff (by linarith) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ l).mp h
  change (k:ℝ)+24 ≤ 25*(1+y)
  linarith

theorem fromPower (kp:1≤K) (qt:2≤q) (i:1≤n) (budget:1+stock K d e≤q^(55*n)) :
    largeScale K d e q≤56*(n:ℝ):=by
  have kn:0≤K:=by linarith
  have v:0≤stock K d e:=by unfold stock;positivity
  have l:=Real.log_pos (show 1<q by linarith)
  have h:=Real.log_le_log (show 0<1+stock K d e by linarith) budget
  rw [Real.log_pow] at h
  have a:Real.log (1+stock K d e)/Real.log q≤((55*n:ℕ):ℝ):=(div_le_iff₀ l).mpr h
  push_cast at a
  unfold largeScale
  have t : (1:ℝ)≤n:=by exact_mod_cast i
  linarith
#print axioms exponentChoice
#print axioms fromPower
end Spacing

end RealRestart
