import GapConverse
import GapCompare

/-! A strict Laguerre lower bound for any finite law with one flat contact.
The number of sites need not equal half the order. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan

theorem trialDegree {m : ℕ} {P : ℝ[X]} (hd : P.natDegree < m) (r : ℝ) :
    ((X-C r)*P^2).natDegree < 2*m := by
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_sub_C,natDegree_pow]
  omega

namespace Layout
variable {n m : ℕ} {ν : ℝ} (a : Layout n)

theorem highSite (hν : 0 < ν) (h : a.PotentialExact ν m)
    {v : ℝ} (root : eval v (lag m) = 0) : ∃ i, v < a.x i := by
  have : Nonempty (Fin n) := ⟨⟨0,a.hasSite⟩⟩
  obtain ⟨_,_,sp,se,_⟩ := exactRoots (lagData m).1 (lagData m).2.1 (lagNe m)
  have hv := sp v ((se v).mpr root)
  obtain ⟨P,hp,hd,ortho⟩ := trialUpper root
  have z := h _ (trialDegree hd v)
  by_contra! le
  apply (ne_of_gt _) z
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  apply mul_pos (a.prob i)
  apply sub_pos.mpr
  apply lt_of_le_of_lt _ (mul_pos (sq_pos_of_pos hν) (compareUpper (a.pos i) hv hp ortho))
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le i)) (sq_nonneg _))

theorem lowSite (hν : 0 < ν) (h : a.PotentialExact ν m)
    {u : ℝ} (root : eval u (lagOne m) = 0) : ∃ i, a.x i < u := by
  have : Nonempty (Fin n) := ⟨⟨0,a.hasSite⟩⟩
  obtain ⟨_,_,sp,se,_⟩ := exactRoots (lagOneData m).1 (lagOneData m).2.1 (lagOneNe m)
  have hu := sp u ((se u).mpr root)
  obtain ⟨P,hp,hd,ortho⟩ := trialLower root
  have z := h _ (trialDegree hd u)
  by_contra! le
  apply (ne_of_lt _) z
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  apply mul_neg_of_pos_of_neg (a.prob i)
  apply sub_neg.mpr
  apply lt_of_lt_of_le (mul_neg_of_pos_of_neg (sq_pos_of_pos hν)
    (compareLower (a.pos i) hu hp ortho))
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (sub_nonneg.mpr (le i)) (sq_nonneg _))

theorem flatLower (h : a.Flat m) {u v : ℝ} (hu : eval u (lagOne m) = 0)
    (hv : eval v (lag m) = 0) :
    ∃ i j, v < a.x i ∧ a.x j < u ∧ v/u < a.x i/a.x j := by
  obtain ⟨ν,hν,eq⟩ := a.flatPotential h
  obtain ⟨i,hi⟩ := a.highSite hν eq hv
  obtain ⟨j,hj⟩ := a.lowSite hν eq hu
  exact ⟨i,j,hi,hj,div_lt_div₀ hi hj.le (a.pos i).le (a.pos j)⟩

#print axioms flatLower
end Layout
end BrownianSpan

