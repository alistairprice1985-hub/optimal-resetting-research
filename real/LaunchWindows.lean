import LaunchBeneficial
import LaunchExact

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper Set Topology Filter
variable {H B h₀ : ℝ} {s : ℕ → ℝ} {lengths : ℝ → ℝ → Prop}

/-- An increasing list of n positive sublevel witnesses. Every consecutive
pair is separated by a point at or above the threshold. Equality suffices. -/
def Windows (f : ℝ → ℝ) (H : ℝ) (n : ℕ) : Prop :=
  ∃ s : ℕ → ℝ, (∀ i, i < n → 0 < s i ∧ f (s i) < H) ∧
    ∀ i, i+1 < n → ∃ r, s i < r ∧ r < s (i+1) ∧ H ≤ f r

/-- The interval starts at the first improving observation. This also
applies when an entire set of rates has precisely the threshold value. -/
theorem winToPeak (v : Windows f H n) (h : H ≤ f 0)
    (p : ContinuousOn f (Ioi 0)) : TailRates f (n-1) := by
  obtain ⟨s, low, sep⟩ := v
  have peak (i : ℕ) (j : i < n-1) :
      ∃ t, s i < t ∧ t < s (i+1) ∧ deriv f t = 0 := by
    obtain ⟨r, a, b, c⟩ := sep i (by omega)
    have sub : Icc (s i) (s (i+1)) ⊆ Ioi 0 :=
      fun _ j => lt_of_lt_of_le (low i (by omega)).1 j.1
    obtain ⟨t, ht, hi⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (s i) (s (i+1))).Nonempty from ⟨r,a.le,b.le⟩) (p.mono sub)
    rw [isMaxOn_iff] at hi
    have rise := c.trans (hi _ ⟨a.le, b.le⟩)
    have l := ((low i (by omega)).2.trans_le rise).ne
    have u := ((low (i+1) (by omega)).2.trans_le rise).ne
    have d := lt_of_le_of_ne ht.1 (fun e => l (congrArg f e))
    have e := lt_of_le_of_ne ht.2 (fun e => u (congrArg f e.symm))
    rw [←isMaxOn_iff] at hi
    exact ⟨t,d,e,(hi.isLocalMax (Icc_mem_nhds d e)).deriv_eq_zero⟩
  choose! t ht using peak
  have mono (i j : ℕ) (ij : i ≤ j) (jn : j < n) : s i ≤ s j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      obtain ⟨_, a, b, _⟩ := sep j jn
      exact (ih (by omega)).trans (a.trans b).le
  have inc (i j : ℕ) (ij : i < j) (jn : j < n-1) : t i < t j :=
    ((ht i (by omega)).2.1.trans_le (mono _ j ij (by omega))).trans (ht j jn).1
  refine ⟨t, ⟨fun i j => (low i (by omega)).1.trans (ht i j).1,?_,?_⟩,?_⟩
  · intro i j ij jn
    rcases ij.eq_or_lt with rfl | lt
    · exact le_rfl
    exact (inc i j lt jn).le
  · intro i j ij jn eq
    have same : i = j := ij.eq_or_lt.resolve_right (fun a => (inc _ _ a jn).ne eq)
    subst j
    rw [Nat.sub_self,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (ht _ jn).2.2
  intro i j
  exact ⟨s i,(low _ (by omega)).1,(ht i j).1.le,(low _ (by omega)).2.le.trans h⟩

variable {π : Observations c b d e} {Y : ℝ → Records (Space c b d e) → Space c b d e}

theorem windowTail (a : Runs g π Y) (low : H ≤ reported g π Y 0)
    (v : Windows (reported g π Y) H n) : TailRates (reported g π Y) (n-1) := by
  apply winToPeak v low
  intro x hx
  have t := ordinary ((g.solved complete).2 1 0 (by omega)) (mem_Ioi.mp hx)
  have eq (r : ℝ) (rp : 0 < r) : reported g π Y r = g.meanTable complete 0 r :=
    (a.eq rp.le).trans ((RealRestart.canonical g).positive r rp)
  exact (liftDerivative eq (mem_Ioi.mp hx) t).continuousAt.continuousWithinAt

/-- For every medium and every threshold at most the no-reset mean,
one fewer than the number of components is bounded by the tail scale. -/
theorem windowBound (a : Runs g π Y) (bp : 0 < b)
    (low : H ≤ reported g π Y 0) (v : Windows (reported g π Y) H n) :
    (((n-1:ℕ):ℝ) ≤ 10^22 * fixedScale K b c d e) :=
  tailUpper g bp le_rfl le_rfl (laterRates a.eq _ (windowTail a low v))

#print axioms winToPeak
#print axioms windowTail
#print axioms windowBound

end RealRestart.Launch
