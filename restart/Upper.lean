import Std

/- Algebraic version of the upper bound. Work over any linearly ordered field.
   A degree d family is in Horner form with coefficients c + t b(t)
   where b is bounded for 0 ≤ t ≤ 1. One can rescale a smaller interval.
   The second component is the formal rate derivative. -/
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
abbrev Fn (R : Type) := R → R → R

def Bdd (f : Fn R) : Prop :=
  ∃ B : R, 0 < B ∧ ∀ t r : R, 0 ≤ t → t ≤ 1 → -1 ≤ r → r ≤ 1 →
    -B ≤ f t r ∧ f t r ≤ B

variable {f g : Fn R}
theorem Bdd.const (a : R) : Bdd (fun _ _ => a) := by
  have ho := zero_lt_one (R := R)
  by_cases h : a < 0
  · exact ⟨1-a, by grind, by intros; grind⟩
  · exact ⟨1+a, by grind, by intros; grind⟩

theorem Bdd.rate : Bdd (fun (_ : R) r => r) :=
  ⟨1,zero_lt_one,by intros; grind⟩

theorem Bdd.time : Bdd (fun (t : R) _ => t) :=
  ⟨1,zero_lt_one,by intros; have := zero_lt_one (R := R); grind⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun t r => f t r + g t r) := by
  obtain ⟨A,ha,u⟩ := hf
  obtain ⟨B,hb,v⟩ := hg
  refine ⟨A+B, by grind, ?_⟩
  intro t r a b c d
  have := u t r a b c d
  have := v t r a b c d
  grind

theorem Bdd.neg (hf : Bdd f) : Bdd (fun t r => -f t r) := by
  obtain ⟨A,ha,u⟩ := hf
  refine ⟨A,ha,?_⟩
  intro t r a b c d
  have := u t r a b c d
  grind

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun t r => f t r * g t r) := by
  obtain ⟨A,ha,u⟩ := hf
  obtain ⟨B,hb,v⟩ := hg
  refine ⟨A*B, mul_pos ha hb, ?_⟩
  intro t r a b c d
  obtain ⟨x,y⟩ := u t r a b c d
  obtain ⟨z,w⟩ := v t r a b c d
  have := mul_le_mul_of_nonneg_right x (show 0 ≤ B by grind)
  have := mul_le_mul_of_nonneg_right y (show 0 ≤ B by grind)
  by_cases h : 0 ≤ f t r
  · have := mul_le_mul_of_nonneg_left z h
    have := mul_le_mul_of_nonneg_left w h
    grind
  · have hn : f t r ≤ 0 := by grind
    have := mul_le_mul_of_nonpos_left z hn
    have := mul_le_mul_of_nonpos_left w hn
    grind

inductive Poly : Nat → Fn R → Fn R → Prop
| zero : Poly 0 (fun _ _ => 0) (fun _ _ => 0)
| step {n : Nat} {p d : Fn R} (a : R) (b : R → R) (hb : Bdd (fun t _ => b t))
    (prev : Poly n p d) :
    Poly (n+1) (fun t r => a + t*b t + r*p t r) (fun t r => p t r + r*d t r)

variable {n : Nat} {p q dp dq : Fn R}
theorem bounded (hp : Poly n p dp) : Bdd p ∧ Bdd dp := by
  induction hp with
  | zero => exact ⟨Bdd.const _,Bdd.const _⟩
  | step a b hb _ ih =>
    exact ⟨((Bdd.const a).add (Bdd.time.mul hb)).add (Bdd.rate.mul ih.1),
      ih.1.add (Bdd.rate.mul ih.2)⟩

open Field.IsOrdered
theorem smaller {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ h : R, 0 < h ∧ h < a ∧ h < b := by
  have ho := zero_lt_one (R := R)
  have ht : (0 : R) < 2 := by grind
  by_cases h : a < b
  · refine ⟨a*2⁻¹, mul_pos ha (inv_pos_iff.mpr ht), ?_⟩
    have : a*2⁻¹ < a := (mul_inv_lt_iff_lt_mul _ _ ht).mpr (by grind)
    grind
  · refine ⟨b*2⁻¹, mul_pos hb (inv_pos_iff.mpr ht), ?_⟩
    have : b*2⁻¹ < b := (mul_inv_lt_iff_lt_mul _ _ ht).mpr (by grind)
    grind

theorem atRate (hf : Bdd f) {r : R} (a : -1 ≤ r) (b : r ≤ 1) :
    Bdd (fun t _ => f t r) := by
  obtain ⟨B,h,u⟩ := hf
  exact ⟨B,h,fun t _ c d _ _ => u t r c d a b⟩

theorem expansion (hp : Poly n p dp) {r : R} (a : -1 ≤ r) (b : r ≤ 1) :
    ∃ w : Fn R, Bdd w ∧ ∀ t h, p t (r+h) = p t r + h*(dp t r + h*w t h) := by
  induction hp with
  | zero => exact ⟨_, Bdd.const 0, by intros; grind⟩
  | step x y hy prev ih =>
    obtain ⟨w,hw,e⟩ := ih
    refine ⟨_, (atRate (bounded prev).2 a b).add (((Bdd.const r).add Bdd.rate).mul hw), ?_⟩
    intro t h
    dsimp only
    rw [e]
    grind

/-- Local minimum expressed without division. Equivalent for a denominator
    nonzero near r with locally constant sign. -/
def Minimum (p q : Fn R) (t r : R) : Prop :=
  ∃ δ : R, 0 < δ ∧ ∀ h : R, -δ < h → h < δ →
    p t r * q t (r+h) ≤ p t (r+h) * q t r

theorem fermat {t δ d : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hδ : 0 < δ) (hf : Bdd f)
    (hl : ∀ h : R, -δ < h → h < δ → 0 ≤ h*(d+h*f t h)) : d = 0 := by
  obtain ⟨B,hb,b⟩ := hf
  obtain ⟨e,he,h1,h2⟩ := smaller hδ (zero_lt_one (R := R))
  rcases LinearOrder.trichotomy 0 d with hd | hd | hd
  · obtain ⟨h,hh,hs,hb'⟩ := smaller he (mul_pos hd (inv_pos_iff.mpr hb))
    have hsmall := (lt_mul_inv_iff_mul_lt _ _ hb).mp hb'
    have hw := (b t (-h) ht hu (by grind) (by grind)).2
    have hx := mul_le_mul_of_nonneg_left hw (show 0 ≤ h by grind)
    have hz := hl (-h) (by grind) (by grind)
    have := mul_neg_of_neg_of_pos (show -h < 0 by grind)
      (show 0 < d + -h*f t (-h) by grind)
    grind
  · exact hd.symm
  · obtain ⟨h,hh,hs,hb'⟩ := smaller he (mul_pos (show 0 < -d by grind) (inv_pos_iff.mpr hb))
    have hsmall := (lt_mul_inv_iff_mul_lt _ _ hb).mp hb'
    have hw := (b t h ht hu (by grind) (by grind)).2
    have hx := mul_le_mul_of_nonneg_left hw (show 0 ≤ h by grind)
    have hz := hl h (by grind) (by grind)
    have := mul_neg_of_pos_of_neg hh (show d + h*f t h < 0 by grind)
    grind

theorem stationary {m : Nat} (hp : Poly n p dp) (hq : Poly m q dq)
    {t r : R} (ht : 0 ≤ t) (hu : t ≤ 1) (a : -1 ≤ r) (b : r ≤ 1)
    (hl : Minimum p q t r) : dp t r * q t r - p t r * dq t r = 0 := by
  obtain ⟨δ,hδ,l⟩ := hl
  obtain ⟨w,hw,e⟩ := expansion hp a b
  obtain ⟨v,hv,j⟩ := expansion hq a b
  apply fermat ht hu hδ ((hw.mul (Bdd.const (q t r))).add ((hv.mul (Bdd.const (p t r))).neg))
  intro h x y
  have k := l h x y
  rw [e,j] at k
  grind
end Upper
