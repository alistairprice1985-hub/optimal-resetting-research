import FineSpread

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem sides (p : 0<u) (l : u<1) (i j : ℕ) :
    tail u i^4 * tail u j^4 ≤ basis (node u) (i+1+j) i (node u i) := by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  induction j with
  | zero =>
    have h:=leftPiece p l (le_refl i)
    unfold basis at h ⊢
    simpa [tail,prodN] using h
  | succ j ih =>
    have a:=pair p l i (j+1)
    rw [show i+(j+1)=i+1+j by omega,factorSwap] at a
    have b:=mul_le_mul ih a (by positivity) (basisNN (node u) (i+1+j) i (node u i))
    unfold basis at b ⊢
    rw [tail,mul_pow,←mul_assoc,←Nat.add_assoc,prodN,if_neg (by omega)]
    exact b

theorem centreCost (hp:0<p) (l:i<k) :
    1 ≤ basis (node (shrink p)) k i (node (shrink p) i) * (2:ℝ)^(32*p) := by
  let j:=k-(i+1)
  have s:=sides (shrinkPos p) (shrinkLt hp) i j
  rw [show i+1+j=k by unfold j;omega] at s
  have l₁:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (productLower hp i) 4
  have l₂:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (productLower hp j) 4
  rw [one_pow,mul_pow] at l₁ l₂
  apply le_trans _ (mul_le_mul_of_nonneg_right s (by positivity : (0:ℝ)≤2^(32*p)))
  have z:=one_le_mul_of_one_le_of_one_le l₁ l₂
  rw [mul_mul_mul_comm,←pow_mul,←pow_add,show 4*p*4+4*p*4=32*p by omega] at z
  exact z

def scale (p:ℕ) := Real.exp (-(128*(p:ℝ)))

theorem power_price (p : ℕ) : scale p * (2:ℝ)^(32*p)≤1 := by
  have r:=Real.add_one_le_exp 1
  have m:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show 2≤Real.exp 1 by linarith) (32*p)
  apply le_trans (mul_le_mul_of_nonneg_left m (show 0≤scale p from (Real.exp_pos _).le))
  rw [scale,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith [show 0≤(p:ℝ) by positivity]

theorem deep (hp:0<p) (l:i<k) :
    scale p≤basis (node (shrink p)) k i (node (shrink p) i) := by
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<2^(32*p))).mp
  exact (power_price p).trans (centreCost hp l)
#print axioms deep

end Spacing

end RealRestart
