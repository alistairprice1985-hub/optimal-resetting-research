import GapGlobal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Exact order of the transformed time gap at the common contact. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout
variable {m : ℕ} (a : Layout m) (ν : ℝ)

def delta (q : ℝ) := a.defect ν q 1

theorem deltaDeriv (k : ℕ) :
    iteratedDeriv k (a.delta ν) = fun z => (-1:ℝ)^k * a.defect ν z (X^k) := by
  induction k with
  | zero => ext z; simp [delta]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    rw [((a.defectDiff ν z (X^k)).const_mul ((-1:ℝ)^k)).deriv,pow_succ,pow_succ' X]
    ring

theorem lowJets (matchRule : a.tilt.Matches ν (2*m)) {k : ℕ} (hk : k < 2*m) :
    iteratedDeriv k (a.delta ν) 1 = 0 := by
  simp only [deltaDeriv]
  rw [a.defectZero ν matchRule (P:=X^k) (by simpa using hk),mul_zero]

theorem leadingSites (hm : 0 < m) :
    ((X:ℝ[X])^(2*m) - a.sites Finset.univ ^ 2).natDegree < 2*m := by
  have d : (a.sites Finset.univ ^ 2).natDegree = 2*m := by
    rw [natDegree_pow,sitesDegree,Finset.card_univ,Fintype.card_fin]
  have h : (a.sites Finset.univ ^ 2).Monic :=
    (monic_prod_X_sub_C a.x Finset.univ).pow _
  refine lt_of_le_of_ne (natDegree_sub_le _ _ |>.trans (by simp [d])) ?_
  intro e
  have ne : (X:ℝ[X])^(2*m) - a.sites Finset.univ ^ 2 ≠ 0 := by
    intro bad
    rw [bad,natDegree_zero] at e
    omega
  apply leadingCoeff_ne_zero.mpr ne
  rw [leadingCoeff,e,coeff_sub,coeff_X_pow_self,←d,h.coeff_natDegree,sub_self]

theorem highJet (hm : 0 < m) (hν : 0 < ν) (matchRule : a.tilt.Matches ν (2*m)) :
    0 < iteratedDeriv (2*m) (a.delta ν) 1 := by
  have h := a.defectZero ν matchRule (a.leadingSites hm)
  rw [map_sub] at h
  simp only [deltaDeriv]
  rw [pow_mul,neg_one_sq,one_pow,one_mul,sub_eq_zero.mp h]
  exact a.fullPositive hm hν 1

#print axioms lowJets
#print axioms highJet
end Layout
end BrownianSpan

