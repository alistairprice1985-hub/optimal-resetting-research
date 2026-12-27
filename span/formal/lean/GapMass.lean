import GapFlow
import GapOscillator

/-!
Mass of the shifted rule at the right endpoint of the interpolation.
The proof uses just the 2m ordinary sine moments, without improper integrals.
-/
noncomputable section
open Set Real
namespace BrownianSpan
namespace Rule
variable {ι : Type*} (r : Rule ι)

/-- Normalization is mass one after undoing the exponential tilt. -/
def mass : ℝ := ∑ i ∈ r.s, r.w i * exp (r.x i)

theorem massLower {m : ℕ} (hm : 0 < m) (hw : ∀ i ∈ r.s, 0 ≤ r.w i) (t : ℝ) :
    r.flow (2*m) t ≤ r.mass := by
  unfold mass flow test
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ exp t * (r.w i * exp (r.x i-t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (cutMinorant m hm (r.x i-t)) (hw i hi)) (exp_pos t).le
    _ = _ := by rw [mul_left_comm, ←exp_add, add_sub_cancel]

private theorem initialSlope {m : ℕ} (hm : 2 ≤ m)
    (rule : r.Matches (tiltBound m) (2*m)) :
    r.slope (2*m) 0 =
      tiltBound m * amplitude m * sin (((2*m:ℕ):ℝ)*arctan (tiltBound m)) := by
  rw [slope, exp_zero, one_mul, r.matchZero rule (le_refl _),
    r.matchZero rule (Nat.sub_le _ 1), ←tiltAmplitude]
  have hp : 0 < 2*m := by omega
  have h := coefDiff (tiltBound m) (2*m-1)
  unfold moment at h
  rw [Nat.sub_add_cancel hp, ←Nat.cast_add_one, Nat.sub_add_cancel hp] at h
  linarith only [h]

theorem flowBound {m : ℕ} (hm : 2 ≤ m)
    (rule : r.Matches (tiltBound m) (2*m)) :
    1 - amplitude m * cos (phase m) - r.flow (2*m) ((m:ℝ)/2) ≤ taylorLoss m := by
  let ν := tiltBound m
  let d := (m:ℝ)/2
  let A := amplitude m
  let a := ((2*m:ℕ):ℝ) * arctan ν
  let f := fun t => 1 - A * cos (ν*t+a) - r.flow (2*m) t
  let g := fun t => ν*A * sin (ν*t+a) - r.slope (2*m) t
  let h := fun t => ν^2*A * cos (ν*t+a) - r.acceleration (2*m) t
  have ff : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have ht := (((hasDerivAt_id' t).const_mul ν).add_const a).cos
    convert ((ht.const_mul A).const_sub 1).sub (r.flowDerivative (2*m) t) using 1
    dsimp [g]
    ring
  have gg : ∀ t, HasDerivAt g (h t) t := by
    intro t
    have ht := (((hasDerivAt_id' t).const_mul ν).add_const a).sin
    convert (ht.const_mul (ν*A)).sub (r.slopeDerivative (2*m) t) using 1
    dsimp [h]
    ring
  have f₀ : f 0 = 0 := by
    dsimp only [f,a,A,ν]
    rw [flow,exp_zero,one_mul,r.matchZero rule le_rfl,coef,tiltAmplitude,mul_zero,zero_add]
    ring
  have g₀ : g 0 = 0 := by
    dsimp only [g,a,A,ν]
    rw [mul_zero,zero_add,r.initialSlope hm rule]
    ring
  have force : ∀ t ∈ Icc 0 d, h t + ν^2*f t ≤ ν^2*taylorSize m := by
    intro t ht
    have eq : r.acceleration (2*m) t + ν^2*r.flow (2*m) t =
        ν^2 * exp t * cut (2*m) (-t) := r.flowForce rule t
    have hi := mul_le_mul_of_nonneg_left (cutResidual ht.1 (show t ≤ (m:ℝ)/2 from ht.2))
      (sq_nonneg ν)
    dsimp only [f,h]
    linarith only [eq,hi]
  have cap : ν*d ≤ π := by
    dsimp [ν,d]
    rw [←mul_div_assoc,tiltTimes hm]
    linarith [pi_gt_d2]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hu : 0 ≤ taylorSize m := by unfold taylorSize; positivity
  have eq : ν*d+a = phase m := by
    dsimp only [a,ν,d,phase]
    push_cast
    rfl
  have hh := oscillator (tiltPositive hm) hd hu cap ff gg f₀ g₀ force
  dsimp only [f] at hh
  rw [eq] at hh
  exact hh

theorem massAbove {m : ℕ} (hm : 2 ≤ m)
    (hw : ∀ i ∈ r.s, 0 ≤ r.w i) (rule : r.Matches (tiltBound m) (2*m)) :
    1 < r.mass := by
  linarith only [normalizationMargin hm, r.flowBound hm rule,
    r.massLower (by omega : 0 < m) hw ((m:ℝ)/2)]

#print axioms massAbove
end Rule
end BrownianSpan
