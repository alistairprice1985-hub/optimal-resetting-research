import LowBase
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

/-- Positivity on quadratic polynomials for the spectral measure weighted by
    (1+r λ)⁻¹ and pushed forward along t = λ/(1+r λ). -/
def Spectral (r : R) (x : Jet R) : Prop :=
  ∀ a b c : R, (∀ t : R, 0 ≤ t → r*t ≤ 1 → 0 ≤ a+b*t+c*t^2) →
    0 ≤ 2*a*x.v-2*b*x.d+c*x.dd

theorem spectralBounds (hr : 0 < r) (h : Spectral r x) :
    Tail x ∧ 0 ≤ x.v+r*x.d := by
  have hn : 0 ≤ x.v := by
    have := h 1 0 0 (by intros; grind)
    grind
  have hd : 0 ≤ -x.d := by
    have := h 0 1 0 (by intros; grind)
    grind
  have h2 : 0 ≤ x.dd := by
    have := h 0 0 1 (by intro t ht h; have := sq_nonneg (a:=t); grind)
    grind
  have hb : 0 ≤ x.v+r*x.d := by
    have := h 1 (-r) 0 (by intros; grind)
    grind
  refine ⟨⟨hn,hd,h2,?_⟩,hb⟩
  by_cases hp : 0 < x.v
  · apply cancel hp
    have t := h (x.d^2) (2*x.d*x.v) (x.v^2) (by
      intro s _ _
      have := sq_nonneg (a:=x.d+x.v*s)
      grind)
    grind
  have he : x.v = 0 := by grind
  have de : x.d = 0 := by
    by_cases hl : x.d < 0
    · have := mul_lt_mul_of_pos_left hl hr
      grind
    grind
  rw [de,he]
  grind

/-- Scalar integral comparison data. F is the mass in the interval [t,ℓ].
    Here L is x.v/K. The integral hypothesis is positivity of the difference
    from any quadratic minorant of F² on [0,L], after integrating explicitly. -/
def Spatial (K : R) (x : Jet R) : Prop :=
  ∃ (L : R) (F : R → R), K*L = x.v ∧
    (∀ t, 0 ≤ t → t ≤ L → x.v-F t ≤ K*t) ∧
    (∀ a b c : R, (∀ t, 0 ≤ t → t ≤ L → a+b*t+c*t^2 ≤ (F t)^2) →
      6*a*L+3*b*L^2+2*c*L^3 ≤ 6*(-x.d))

theorem spatialCube (hk : 0 ≤ K) (h : Spatial K x) : x.v^3 ≤ 3*K*(-x.d) := by
  obtain ⟨L,F,he,hm,hi⟩ := h
  have cmp := hi (x.v^2) (-2*K*x.v) (K^2) (by
    intro t ht hl
    have t1 := hm t ht hl
    have t2 := mul_le_mul_of_nonneg_left hl hk
    have lo : 0 ≤ x.v-K*t := by grind
    have lt : x.v-K*t ≤ F t := by grind
    have := product lo lo lt lt
    grind)
  have e := mul_le_mul_of_nonneg_left cmp hk
  rw [← he] at e ⊢
  grind

theorem armFromData (hk : 0 ≤ K) (hr : 0 < r) (h : Spectral r x)
    (s : Spatial K x) : Arm K r x :=
  ⟨(spectralBounds hr h).1,spatialCube hk s,(spectralBounds hr h).2⟩
end YLow
