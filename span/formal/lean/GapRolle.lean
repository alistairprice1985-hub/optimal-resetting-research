import GapFinite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Polynomial.Roots

/-!
A Rodrigues step adds one positive root. This proof uses weighted Rolle
on the bounded intervals and on the last interval ending at infinity.
-/
noncomputable section
open Real Set Filter Topology Polynomial
namespace BrownianSpan

private theorem tailRolle {f f' : ℝ → ℝ} {a : ℝ} (h : f a = 0)
    (d : ∀ x, HasDerivAt f (f' x) x) (tail : Tendsto f atTop (𝓝 0)) :
    ∃ c, a < c ∧ f' c = 0 := by
  let b := a+1
  have ab : a < b := by dsimp [b]; linarith
  have cont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)
  have cross : ∃ u v, a ≤ u ∧ u < v ∧ f u = f v := by
    rcases lt_trichotomy (f b) 0 with hb | hb | hb
    · obtain ⟨v,bv,hv⟩ := ((eventually_gt_atTop b).and (tail.eventually (lt_mem_nhds hb))).exists
      by_cases hi : f v ≤ 0
      · obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ab.le cont.continuousOn
          (show f v ∈ Icc (f b) (f a) from ⟨hv.le,h.symm ▸ hi⟩)
        exact ⟨u,v,hu.1,hu.2.trans_lt bv,eq⟩
      obtain ⟨u,hu,eq⟩ := intermediate_value_Icc bv.le cont.continuousOn
        (show 0 ∈ Icc (f b) (f v) from ⟨hb.le,(not_le.mp hi).le⟩)
      exact ⟨a,u,le_rfl,ab.trans_le hu.1,h.trans eq.symm⟩
    · exact ⟨a,b,le_rfl,ab,h.trans hb.symm⟩
    · obtain ⟨v,bv,hv⟩ := ((eventually_gt_atTop b).and (tail.eventually (gt_mem_nhds hb))).exists
      by_cases hi : 0 ≤ f v
      · obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ab.le cont.continuousOn
          (show f v ∈ Icc (f a) (f b) from ⟨h.symm ▸ hi,hv.le⟩)
        exact ⟨u,v,hu.1,hu.2.trans_lt bv,eq⟩
      obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' bv.le cont.continuousOn
        (show 0 ∈ Icc (f v) (f b) from ⟨(not_le.mp hi).le,hb.le⟩)
      exact ⟨a,u,le_rfl,ab.trans_le hu.1,h.trans eq.symm⟩
  obtain ⟨u,v,au,uv,eq⟩ := cross
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_zero uv cont.continuousOn eq (fun x _ => d x)
  exact ⟨c,au.trans_lt hc.1,hc'⟩


def nextLag (p : ℝ[X]) (k : ℕ) : ℝ[X] :=
  ((k:ℝ[X])+1-X)*p + X*derivative p

private def weighted (p : ℝ[X]) (k : ℕ) (x : ℝ) :=
  x^(k+1)*exp (-x)*eval x p

private theorem weightedZero (p : ℝ[X]) (k : ℕ) {x : ℝ}
    (h : x = 0 ∨ eval x p = 0) : weighted p k x = 0 := by
  rcases h with rfl | h
  · simp [weighted]
  simp [weighted,h]

private theorem weightedTail (p : ℝ[X]) (k : ℕ) :
    Tendsto (weighted p k) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr (fun x => ?_)
    simp only [weighted, eval_add, mul_add]
  | monomial n a =>
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1+n)).mul_const a
    rw [zero_mul] at h
    refine h.congr (fun x => ?_)
    dsimp [weighted]
    rw [eval_monomial, pow_add]
    ring

private theorem weightedDerivative (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    HasDerivAt (weighted p k) (x^k * exp (-x) * eval x (nextLag p k)) x := by
  have h := ((hasDerivAt_pow (k+1) x).mul ((hasDerivAt_id' x).neg.exp)).mul (p.hasDerivAt x)
  convert h using 1
  simp only [nextLag, eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_natCast,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.mul_apply, Pi.neg_apply]
  ring

private theorem weightedRoot (p : ℝ[X]) (k : ℕ) {x : ℝ} (hx : 0 < x)
    (he : x^k * exp (-x) * eval x (nextLag p k) = 0) :
    eval x (nextLag p k) = 0 := by
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem interRoot (p : ℝ[X]) (k : ℕ) {a b : ℝ}
    (ha : a = 0 ∨ eval a p = 0) (hb : eval b p = 0) (hp : 0 ≤ a) (h : a < b) :
    ∃ c ∈ Ioo a b, eval c (nextLag p k) = 0 := by
  have cont : Continuous (weighted p k) :=
    continuous_iff_continuousAt.mpr (fun x => (weightedDerivative p k x).continuousAt)
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_zero h cont.continuousOn
    ((weightedZero p k ha).trans (weightedZero p k (Or.inr hb)).symm)
    (fun x _ => weightedDerivative p k x)
  exact ⟨c,hc,weightedRoot p k (hp.trans_lt hc.1) eq⟩

theorem lastRoot (p : ℝ[X]) (k : ℕ) {a : ℝ}
    (ha : a = 0 ∨ eval a p = 0) (hp : 0 ≤ a) :
    ∃ c, a < c ∧ eval c (nextLag p k) = 0 := by
  obtain ⟨c,hc,eq⟩ := tailRolle (weightedZero p k ha) (weightedDerivative p k)
    (weightedTail p k)
  exact ⟨c,hc,weightedRoot p k (hp.trans_lt hc) eq⟩

#print axioms interRoot
#print axioms lastRoot
end BrownianSpan
