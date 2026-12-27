import GapTruncated

/-!
Moment matching for the Brownian potential weight. The number of atoms
is independent of the prescribed contact order throughout this argument.
-/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout

variable {n m : ℕ} (a : Layout n) (ν : ℝ)

def PotentialExact (m : ℕ) : Prop :=
  ∀ P : ℝ[X], P.natDegree < 2*m →
    ∑ i, a.p i * (ν^2 * truncatedWeight (a.x i) P -
      exp (-a.x i)*eval (a.x i) P) = 0

def Annihilates (m : ℕ) : Prop :=
  ∀ P : ℝ[X], P.natDegree < 2*m → a.defect ν 1 P = 0

theorem potentialExact (h : a.Annihilates ν m) : a.PotentialExact ν m := by
  let T (P : ℝ[X]) := ∑ i, a.p i * (ν^2 * truncatedWeight (a.x i) P -
    exp (-a.x i)*eval (a.x i) P)
  have step (P : ℝ[X]) (hd : P.natDegree < 2*m) : T P = T (derivative P) := by
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (h P hd)
    unfold T
    rw [←Finset.sum_sub_distrib]
    simp only [defect,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro i _
    have e := truncIBP (a.pos i) P
    rw [map_sub] at e
    rw [neg_one_mul]
    linarith only [congrArg (fun t => a.p i * ν^2 * t) e]
  have iterate (k : ℕ) (P : ℝ[X]) (hd : P.natDegree < 2*m) (hk : P.natDegree ≤ k) :
      T P = 0 := by
    induction k generalizing P with
    | zero =>
      rw [step P hd,derivative_of_natDegree_zero (by omega)]
      simp [T]
    | succ k ih =>
      rw [step P hd]
      by_cases hz : P.natDegree = 0
      · rw [derivative_of_natDegree_zero hz]
        simp [T]
      have drop := natDegree_derivative_lt hz
      exact ih _ (by omega) (by omega)
  exact fun P hd => iterate _ P hd le_rfl

theorem annihilatesOfJets
    (h : ∀ k < 2*m, iteratedDeriv k (a.delta ν) 1 = 0) : a.Annihilates ν m := by
  intro P hd
  rw [P.as_sum_range_C_mul_X_pow' hd,map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have z := h k (Finset.mem_range.mp hk)
  simp only [deltaDeriv] at z
  rw [formC,(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by norm_num)),mul_zero]

#print axioms potentialExact
#print axioms annihilatesOfJets
end Layout
end BrownianSpan

