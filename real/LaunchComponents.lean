import LaunchRangeDesign

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper Set
variable {H : ℝ} {lengths : ℝ → ℝ → Prop}

/-- The subset of strictly positive physical rates beating H. -/
def goodRates (f : ℝ → ℝ) (H : ℝ) := {r : ℝ | 0 < r ∧ f r < H}

/-- In the real order, an increasing list samples different components
exactly when every consecutive pair has a weak separator. -/
theorem windowComponents :
    Windows f H n ↔
    ∃ s : ℕ → ℝ, (∀ i, i < n → s i ∈ goodRates f H) ∧
      ∀ i j, i < j → j < n → s i < s j ∧
        connectedComponentIn (goodRates f H) (s i) ≠
        connectedComponentIn (goodRates f H) (s j) := by
  constructor
  · rintro ⟨s,v,h⟩
    refine ⟨s,v,?_⟩
    have mono (i j : ℕ) (ij : i ≤ j) (jn : j < n) : s i ≤ s j := by
      induction j, ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        obtain ⟨_, a, b, _⟩ := h j jn
        exact (ih (by omega)).trans (a.trans b).le
    intro i j ij jn
    obtain ⟨r,l,u,b⟩ := h i (by omega)
    have c := u.trans_le (mono _ j ij jn)
    refine ⟨l.trans c,?_⟩
    intro eq
    have x : s i ∈ connectedComponentIn (goodRates f H) (s i) :=
      mem_connectedComponentIn (v _ (by omega))
    have y : s j ∈ connectedComponentIn (goodRates f H) (s i) := by
      rw [eq]
      exact mem_connectedComponentIn (v _ jn)
    have t : r ∈ connectedComponentIn (goodRates f H) (s i) :=
      isPreconnected_connectedComponentIn.Icc_subset x y ⟨l.le,c.le⟩
    exact (connectedComponentIn_subset _ _ t).2.not_ge b
  rintro ⟨s,v,p⟩
  refine ⟨s,v,?_⟩
  intro i j
  obtain ⟨lt,ne⟩ := p i (i+1) (by omega) j
  by_contra hn
  apply ne
  apply connectedComponentIn_eq
  have sub : Icc (s i) (s (i+1)) ⊆ goodRates f H := by
    intro r hr
    rcases hr.1.eq_or_lt with k | l
    · rw [← k]
      exact v _ (by omega)
    rcases hr.2.eq_or_lt with k | u
    · rw [k]
      exact v _ j
    exact ⟨(v i (by omega)).1.trans l,
      lt_of_not_ge (fun b => hn ⟨r,l,u,b⟩)⟩
  exact isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl,lt.le⟩ sub ⟨lt.le,le_rfl⟩

/-- The absolute time target may be chosen along with the medium,
and must not exceed the mean time with no resetting. -/
def GoodRanges (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ H : ℝ, H ≤ f 0 ∧ Windows f H n

/-- With the target chosen to suit the medium, the number of ranges has
the fixed global count scale. The upper bound includes a preassigned H. -/
theorem largestRanges (kp : 1 ≤ K) (bp : 0 < b) (cp : 0 < c) (unit : b+c = 1)
    (l : 0 < L₁) (u : 0 < L₂) (full : lengths L₁ L₂)
    (caps : ∀ d e, lengths d e → d ≤ L₁ ∧ e ≤ L₂) :
    ∃ k : ℕ, Largest (At K b c lengths GoodRanges) k ∧
      (b*c)^3*psi K L₁ L₂ ≤ 10^54*(1+(k:ℝ)) ∧
      (k:ℝ) ≤ 1 + 10^22 * fixedScale K b c L₁ L₂ := by
  obtain ⟨w,v,_,_,g,_⟩ := fixedOne kp bp cp unit l u
  obtain ⟨π,Y,r⟩ := existsRuns g
  have small : At K b c lengths GoodRanges 0 :=
    ⟨_,_,full,_,_,_,g,π,Y,r,_,le_rfl,fun _ => 0,by simp,by simp⟩
  have upper (n : ℕ) (z : At K b c lengths GoodRanges n) :
      (n:ℝ) ≤ 1 + 10^22 * fixedScale K b c L₁ L₂ := by
    obtain ⟨d,e,i,_,_,_,m,_,_,a,_,h,p⟩ := z
    have t := tailUpper m bp (caps _ _ i).1 (caps _ _ i).2
      (laterRates a.eq _ (windowTail a h p))
    have j : (n:ℝ) ≤ 1+((n-1:ℕ):ℝ) := by exact_mod_cast (show n ≤ 1+(n-1) by omega)
    linarith
  obtain ⟨k,pk,uk⟩ := peak ⟨_,small⟩ upper
  refine ⟨k,pk,?_,uk⟩
  by_cases z : 10^54 < (b*c)^3*psi K L₁ L₂
  · obtain ⟨j,_,bnd,_,_,_,_,h,π₁,Y₁,q,m,t,_,u,p,a⟩ := windowDesign kp bp cp unit l u z
    have w : At K b c lengths GoodRanges j :=
      ⟨_,_,full,_,_,_,h,π₁,Y₁,q,t,p.le,a t u le_rfl⟩
    have ineq : (j:ℝ) ≤ k := Nat.cast_le.mpr (pk.2 j w)
    linarith
  linarith [Nat.cast_nonneg (α:=ℝ) k]

#print axioms windowComponents
#print axioms largestRanges

end RealRestart.Launch
