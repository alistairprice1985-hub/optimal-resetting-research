import GapLower

/-! Scale equivariance transfers the strict lower bound to any contact point. -/
noncomputable section
open Real Set Polynomial
namespace BrownianSpan
namespace Layout
variable {n m : ℕ} (a : Layout n)

def stretch {s : ℝ} (hs : 0 < s) : Layout n where
  x i := s*a.x i
  p := a.p
  inj := fun _ _ h => a.inj (mul_left_cancel₀ hs.ne' h)
  pos i := mul_pos hs (a.pos i)
  prob := a.prob
  total := a.total

theorem stretchTransform {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (a.stretch hs).transform q = a.transform (s*q) := by
  simp only [stretch,transform]
  apply Finset.sum_congr rfl
  intro i _
  rw [show -q * (s * a.x i) = -(s*q) * a.x i by ring]

theorem stretchTime {s : ℝ} (hs : 0 < s) :
    (a.stretch hs).time = fun q => s^2 * a.time (s*q) := by
  ext q
  rw [time,time,stretchTransform,mul_pow]
  rw [mul_assoc,mul_div_assoc',mul_div_mul_left _ _ (sq_pos_of_pos hs).ne']

theorem smoothAt {q : ℝ} (hq : 0 < q) (k : ℕ) : ContDiffAt ℝ k a.time q := by
  have hf : ContDiff ℝ k a.transform := by
    unfold transform
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))
  exact (contDiffAt_const.sub hf.contDiffAt).div
    ((contDiffAt_id.pow 2).mul hf.contDiffAt)
    (mul_pos (sq_pos_of_pos hq) (a.transformPos a.hasSite q)).ne'

theorem stretchJet {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iteratedDeriv k (a.stretch hs).time 1 = s^2*(s^k*iteratedDeriv k a.time s) := by
  have h : ContDiffOn ℝ k a.time (Ioi 0) :=
    fun _ hq => (a.smoothAt hq k).contDiffWithinAt
  have d : UniqueDiffOn ℝ (Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  have t : MapsTo (s * ·) (Ioi 0) (Ioi 0) := fun _ hq => mul_pos hs hq
  have p : (1:ℝ) ∈ Ioi 0 := (zero_lt_one : (0:ℝ)<1)
  have e := iteratedDerivWithin_comp_const_smul p d h s t
  have g : ContDiffAt ℝ k (fun q => a.time (s*q)) 1 :=
    (a.smoothAt (mul_pos hs zero_lt_one) k).comp 1 (contDiffAt_const.mul contDiffAt_id)
  rw [iteratedDerivWithin_eq_iteratedDeriv d g p, mul_one,
    iteratedDerivWithin_eq_iteratedDeriv d (a.smoothAt hs k) hs, smul_eq_mul] at e
  rw [a.stretchTime hs,iteratedDeriv_const_mul_field,e]

theorem lowerAt {s u v : ℝ} (hs : 0 < s)
    (h : ∀ k : ℕ, 0 < k → k < 2*m → iteratedDeriv k a.time s = 0)
    (hu : eval u (lagOne m) = 0) (hv : eval v (lag m) = 0) :
    ∃ i j, v < s*a.x i ∧ s*a.x j < u ∧ v/u < a.x i/a.x j := by
  have f : (a.stretch hs).Flat m := by
    intro k p d
    rw [stretchJet,h k p d,mul_zero,mul_zero]
  obtain ⟨i,j,hi,hj,r⟩ := (a.stretch hs).flatLower f hu hv
  change v/u < s*a.x i/(s*a.x j) at r
  rw [mul_div_mul_left _ _ hs.ne'] at r
  exact ⟨i,j,hi,hj,r⟩

#print axioms lowerAt
end Layout
end BrownianSpan

