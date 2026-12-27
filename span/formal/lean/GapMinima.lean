import GapSaturation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Specializations to distinct double contacts and global optima. -/
noncomputable section
open Real Filter Topology Set
namespace BrownianSpan
namespace Layout
variable {n : ℕ} (a : Layout n)

def Minimizer (q : ℝ) := 0 < q ∧ ∀ z, 0 < z → a.time q ≤ a.time z

theorem doubleZero {z c : ℝ} (eq : a.time z = c) (d : deriv a.time z = 0) :
    ∀ k < 2, iteratedDeriv k (a.excess c) z = 0 := by
  intro k hk
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · rw [iteratedDeriv_zero,excess,eq,neg_add_cancel]
  · unfold excess
    rw [iteratedDeriv_const_add (by decide : 0 < 1),iteratedDeriv_one,d]

theorem minimizerStationary {z : ℝ} (h : a.Minimizer z) : deriv a.time z = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [Ioi_mem_nhds h.1] with q hq
  exact h.2 q hq

theorem minimizerCount (S : Finset ℝ) (h : ∀ z ∈ S, a.Minimizer z) :
    S.card ≤ n := by
  rcases S.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · simp
  have p := (h q hq).1
  have same : ∀ z ∈ S, a.time z = a.time q := fun z hz =>
    le_antisymm ((h z hz).2 q p) ((h q hq).2 z (h z hz).1)
  have cap := a.contactCount (a.timePos p) (S:=S) (d:=fun _ => 2)
    (fun z hz => (h z hz).1) (fun z hz => a.doubleZero (same z hz)
      (a.minimizerStationary (h z hz)))
  simp only [Finset.sum_const,smul_eq_mul] at cap
  omega

theorem doubleSaturation {c : ℝ} (hc : 0 < c) {S : Finset ℝ}
    (size : S.card = n) (h : ∀ z ∈ S, 0 < z ∧ a.time z = c ∧ deriv a.time z = 0) :
    (∀ z, 0 < z → z ∉ S → c < a.time z) ∧
    (∀ z ∈ S, a.Minimizer z ∧ iteratedDeriv 2 a.time z ≠ 0) := by
  obtain ⟨strict,exactOrder⟩ := a.saturation hc (S:=S) (d:=fun _ => 1)
    (fun z hz => (h z hz).1) (fun _ _ => Nat.zero_lt_one) (by simpa using size)
    (fun z hz => a.doubleZero (h z hz).2.1 (h z hz).2.2)
  refine ⟨strict,fun z hz => ⟨⟨(h z hz).1,?_⟩,(exactOrder z hz).2⟩⟩
  intro y hy
  rw [(h z hz).2.1]
  by_cases e : y ∈ S
  · exact (h y e).2.1.ge
  exact (strict y hy e).le

#print axioms minimizerCount
#print axioms doubleSaturation
end Layout
end BrownianSpan

