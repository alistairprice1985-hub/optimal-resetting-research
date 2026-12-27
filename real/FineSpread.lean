import Realize
import FineBinomial
import FineProduct

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

def node (u:ℝ) (i:ℕ) := 1-u^i

theorem kernel (z₀:0<z) (z₁:z≤1) (v₀:0≤v) (v₁:v≤1) :
    (1-v)^2≤factor (1-z) (1-z*v) := by
  have e : 1-(1-z)*(1-z*v)=z*(1+(1-z)*v) := by ring
  have w:=mul_nonneg (sub_nonneg.mpr z₁) v₀
  have j:0<z*(1+(1-z)*v):=mul_pos z₀ (by linarith)
  have y : (1-v)*(1+(1-z)*v)≤1 := by
    have i:=mul_le_mul_of_nonneg_left (show 1+(1-z)*v≤1+v by nlinarith)
      (sub_nonneg.mpr v₁)
    nlinarith [sq_nonneg v]
  rw [factor,←div_eq_mul_inv,e]
  apply (le_div_iff₀ j).mpr
  have t:=mul_le_mul_of_nonneg_left y (mul_nonneg z₀.le (sub_nonneg.mpr v₁))
  linarith only [t]

theorem pair (p : 0<u) (l : u<1) (i h:ℕ) :
    (1-u^h)^4 ≤ factor (node u i) (node u (i+h)) ^ 2 := by
  unfold node
  rw [pow_add]
  have v:=kernel (pow_pos p i) (pow_le_one₀ p.le l.le) (pow_nonneg p.le h)
    (pow_le_one₀ p.le l.le)
  rw [show 4=2*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) v 2

theorem factorSwap (x y:ℝ) : factor x y ^2=factor y x ^2 := by
  unfold factor
  rw [mul_comm y x,show y-x= -(x-y) by ring,neg_mul,neg_sq]

theorem leftPiece (p : 0<u) (l : u<1) (e : k ≤ i) :
    (tail u i)^4 ≤ basis (node u) k i (node u i) * (tail u (i-k))^4 := by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  induction k with
  | zero => simp [basis,prodN]
  | succ k ih =>
    have o : i≠k:=by omega
    have v:=pair p l k (i-(k+1)+1)
    rw [show k+(i-(k+1)+1)=i by omega] at v
    have h:=ih (by omega)
    rw [show i-k=i-(k+1)+1 by omega,tail,mul_pow] at h
    have r:=mul_le_mul_of_nonneg_left v (mul_nonneg (basisNN (node u) k i (node u i))
      (show 0≤tail u (i-(k+1))^4 by positivity))
    unfold basis at *
    rw [prodN,if_neg o]
    linarith only [h,r]
#print axioms leftPiece

end Spacing

end RealRestart
