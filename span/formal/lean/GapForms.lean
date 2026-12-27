import GapGauss
import GapDefinite

/-! Strict positivity of the signed functional and its full Rayleigh bounds. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan

def affine (ν : ℝ) : ℝ[X] := 1 - C (ν/π) * X

theorem affineEval (ν y : ℝ) : eval y (affine ν) = 1-ν*y/π := by
  rw [affine,eval_sub,eval_one,eval_C_mul,eval_X]
  ring

theorem affineDegree (ν : ℝ) : (affine ν).natDegree ≤ 1 := by
  apply le_trans (natDegree_sub_le _ _)
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le)

theorem gaussLower {n : ℕ} {P Q : ℝ[X]} {c : ℝ} (hn : 0 < n)
    (deg : Q.natDegree + 2*P.natDegree < 2*n)
    (lower : ∀ x, eval x (lagOne n) = 0 → c ≤ eval x Q) :
    c * unweighted.w (P^2) ≤ unweighted.w (Q * P^2) := by
  have dp : (P^2).natDegree ≤ 2*P.natDegree := natDegree_pow_le
  have dpq : (Q*P^2 - C c*P^2).natDegree < 2*n := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
  have h := gaussSign hn dpq (by
    intro x hx
    rw [eval_sub,eval_mul,eval_C_mul,eval_pow]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (lower x hx) (sq_nonneg _)))
  rw [map_sub, Kernel.w_C_mul] at h
  exact sub_nonneg.mp h

theorem weightedUpper₀ (ν : ℝ) (P : ℝ[X]) :
    (sincWeight ν).w (P^2) ≤ unweighted.w (P^2) := by
  apply Kernel.w_le
  intro y _
  rw [eval_pow]
  exact mul_le_mul_of_nonneg_left (sinc_le_one _) (sq_nonneg _)

theorem weightedLower₀ {ν : ℝ} (hp : 0 ≤ ν) (P : ℝ[X]) :
    unweighted.w (affine ν * P^2) ≤ (sincWeight ν).w (P^2) := by
  apply Kernel.w_le
  intro y hy
  simp only [eval_mul,eval_pow,affineEval,unweighted,sincWeight,mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sincLower (mul_nonneg hp hy.le)) (sq_nonneg _)

theorem weightedLower₁ {ν : ℝ} (hp : 0 ≤ ν) (P : ℝ[X]) :
    unweighted.w (X * affine ν * P^2) ≤ (sincWeight ν).w (X*P^2) := by
  apply Kernel.w_le
  intro y hy
  simp only [eval_mul,eval_X,eval_pow,affineEval,unweighted,sincWeight,mul_one]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (sincLower (mul_nonneg hp hy.le))
    (mul_nonneg hy.le (sq_nonneg _))

theorem capPos {m : ℕ} {ν x : ℝ} (hm : 2 ≤ m) (hp : 0 ≤ ν)
    (hv : ν ≤ tiltBound m) (hx : x ≤ 4*(m:ℝ)) : 0 < 1-ν*x/π := by
  apply sub_pos.mpr
  apply (div_lt_one pi_pos).mpr
  linarith only [tiltCap hm hp hv hx,pi_gt_d2]

namespace Endpoints
variable {m : ℕ} (e : Endpoints m)

theorem formPositive {ν : ℝ} {P : ℝ[X]} (hm : 2 ≤ m) (hp : 0 ≤ ν)
    (hv : ν ≤ tiltBound m) (hd : P.natDegree < m) (hz : P ≠ 0) :
    0 < (sincWeight ν).w (P^2) := by
  let e' := Classical.choice (endpointsExist m hm)
  have h := affineDegree ν
  calc
    0 < (1-ν*e'.b/π) * unweighted.w (P^2) :=
      mul_pos (capPos hm hp hv (e'.oldBound hm).le) (ordinaryPositive hz)
    _ ≤ unweighted.w (affine ν * P^2) := by
      apply gaussLower (by omega : 0 < m) (by omega)
      intro x hx
      rw [affineEval]
      have p := mul_le_mul_of_nonneg_left (e'.old.2 hx) hp
      exact sub_le_sub_left (div_le_div_of_nonneg_right p pi_pos.le) 1
    _ ≤ _ := weightedLower₀ hp P

theorem formLower {ν : ℝ} {P : ℝ[X]} (hm : 2 ≤ m) (hp : 0 ≤ ν)
    (hv : ν ≤ tiltBound m) (hd : P.natDegree < m) :
    e.ℓ*(1-ν*e.ℓ/π) * (sincWeight ν).w (P^2) ≤ (sincWeight ν).w (X*P^2) := by
  have h : (X * affine ν).natDegree ≤ 2 := by
    apply le_trans natDegree_mul_le
    rw [natDegree_X]
    have := affineDegree ν
    omega
  have c := capPos hm hp hv (e.ordered.trans (e.rightBound hm).le)
  calc
    _ ≤ e.ℓ*(1-ν*e.ℓ/π) * unweighted.w (P^2) :=
      mul_le_mul_of_nonneg_left (weightedUpper₀ ν P) (mul_pos e.firstPos c).le
    _ ≤ unweighted.w (X*affine ν * P^2) := by
      apply gaussLower (show 0 < m+1 by omega) (by omega)
      intro x hx
      rw [eval_mul,eval_X,affineEval]
      exact tiltQuadratic hm hp hv (e.rightBound hm).le (e.firstSmall hm).le
        (e.first.2 hx) (e.right.2 hx)
    _ ≤ _ := weightedLower₁ hp P

theorem formUpper {ν : ℝ} {P : ℝ[X]} (hm : 2 ≤ m) (hp : 0 ≤ ν)
    (hv : ν ≤ tiltBound m) (hd : P.natDegree < m) :
    (sincWeight ν).w (X*P^2) ≤ e.b * (sincWeight ν).w (P^2) := by
  have h : unweighted.w ((X-C e.b) * P^2) ≤ 0 := by
    have deg : ((C e.b-X)*P^2).natDegree < 2*m := by
      have b : (C e.b-X).natDegree ≤ 1 := by
        apply le_trans (natDegree_sub_le _ _)
        simp
      apply lt_of_le_of_lt natDegree_mul_le
      have q : (P^2).natDegree ≤ 2*P.natDegree := natDegree_pow_le
      omega
    have s := gaussSign (by omega : 0 < m) deg (by
      intro x hx
      rw [eval_mul,eval_sub,eval_C,eval_X,eval_pow]
      exact mul_nonneg (sub_nonneg.mpr (e.old.2 hx)) (sq_nonneg _))
    rw [show X-C e.b = -(C e.b-X) by ring, neg_mul, map_neg]
    exact neg_nonpos.mpr s
  have mvt : (sincWeight ν).w ((X-C e.b) * P^2) ≤
      unweighted.w (C (sinc (ν*e.b)) * ((X-C e.b)*P^2)) := by
    apply Kernel.w_le
    intro y hy
    simp only [eval_mul,eval_sub,eval_X,eval_C,eval_pow,unweighted,sincWeight,mul_one]
    have t := sincDrift hp e.oldPos.le hy.le (tiltCap hm hp hv (e.oldBound hm).le)
    linarith only [mul_nonpos_of_nonpos_of_nonneg t (sq_nonneg (eval y P))]
  rw [Kernel.w_C_mul] at mvt
  have pos := (capPos hm hp hv (e.oldBound hm).le).le.trans
    (sincLower (mul_nonneg hp e.oldPos.le))
  have hh := mvt.trans (mul_nonpos_of_nonneg_of_nonpos pos h)
  rw [sub_mul,map_sub, Kernel.w_C_mul] at hh
  exact sub_nonpos.mp hh

#print axioms formPositive
#print axioms formLower
#print axioms formUpper
end Endpoints
end BrownianSpan
