import CoreTailTiny
import CoreDistribution

/-! Compare with one normalized flat layout. This avoids requiring
the three span bounds as separate assumptions. -/
noncomputable section
open Real ResetSpanCheck
namespace BrownianSpan

/-- A minimum in the relaxed problem cannot have larger span than a
flat m-site layout with unique global minimum at one. -/
def BeatsFlat (m : ℕ) (a B : ℝ) : Prop :=
  ∀ r : Layout m, r.Flat m →
    (∀ q : ℝ, 0 < q → q ≠ 1 → r.time 1 < r.time q) →
    ∃ i j, B/a ≤ r.x i/r.x j

/-- One-sided normalization bracket, needed only in the two small sizes. -/
def FrequencyFloor (m : ℕ) (l : ℝ) : Prop :=
  ∀ (r : Layout m) (ν : ℝ), 0 < ν → r.time 1 = 1/ν^2 → r.Flat m → l ≤ ν

variable {n m : ℕ} {a B : ℝ}

theorem spanCapOfFlat (hm : 2 ≤ m) (ha : 0 < a) (best : BeatsFlat m a B)
    (two : m=2 → FrequencyFloor 2 (23/100))
    (three : m=3 → FrequencyFloor 3 (14/100)) : SpanCap m a B := by
  obtain ⟨e⟩ := endpointsExist m hm
  obtain ⟨ν,hν,r,_,_,cap,_,he,opt,flat,_⟩ := flatUpper e hm
  obtain ⟨i,j,hij⟩ := best r flat opt
  have van := r.flatMiss hν.1 he (by omega : 0 < m) flat
  refine ⟨?_,?_,fun _ => ⟨e,hij.trans (cap i j)⟩⟩
  · intro h
    subst m
    have low := two rfl r ν hν.1 he flat
    have high := r.asLaw.freqTwo hν.1 van (by decide)
    have z := hij.trans_lt (r.span2 low high.le he flat i j)
    rw [div_lt_iff₀ ha] at z
    linarith only [z]
  · intro h
    subst m
    have low := three rfl r ν hν.1 he flat
    have high := r.asLaw.freqThree hν.1 van (by decide)
    have z := hij.trans_lt (r.span3 low high.le he flat i j)
    exact ((div_lt_iff₀ ha).mp z).le

theorem Layout.competitiveCDF (d : Layout n) (hm : 2 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (top : ∀ i, d.x i ≤ B)
    (best : BeatsFlat m a B) (flat : d.Flat (m-1))
    (opt : ∀ q : ℝ, 0 < q → d.time 1 ≤ d.time q)
    (two : m=2 → FrequencyFloor 2 (23/100))
    (three : m=3 → FrequencyFloor 3 (14/100)) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) :=
  d.distributionBound hm ap lo top (spanCapOfFlat hm ap best two three) flat opt

theorem Layout.largeCompetitiveCDF (d : Layout n) (hm : 4 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (top : ∀ i, d.x i ≤ B)
    (best : BeatsFlat m a B) (flat : d.Flat (m-1))
    (opt : ∀ q : ℝ, 0 < q → d.time 1 ≤ d.time q) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) :=
  d.competitiveCDF (by omega) ap lo top best flat opt
    (fun h => False.elim (by omega)) (fun h => False.elim (by omega))

#print axioms spanCapOfFlat
#print axioms Layout.competitiveCDF
#print axioms Layout.largeCompetitiveCDF
end BrownianSpan
