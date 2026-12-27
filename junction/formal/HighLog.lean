import HighGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count Moments
variable {v : Nat → R} {f : Nat → R → R}

theorem finiteSlope (h : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (n : Nat) :
    Moments.partialSum (terms v r) n * coef v r n 0 = r * coef v r n 1 := by
  induction n with
  | zero => simp only [Moments.partialSum,coef]; grind
  | succ n ih =>
    have q : terms v r n * factor v r n = r*v n := clearContrib hr (h n)
    rw [Moments.partialSum,coef,coef]
    grind

theorem mulSup {u : Nat → R} (sup : ∀ c, (∀ n, u n ≤ c) → b ≤ c)
    (ha : 0 < a) (q : ∀ n, a*u n ≤ t) : a*b ≤ t := by
  have e : a*(a⁻¹*t) = t := by have := Field.inv_mul_cancel (a:=a) (by grind); grind
  have l := sup (a⁻¹*t) (fun n => (mul_le_mul_iff_of_pos_left ha).mp (by rw [e]; exact q n))
  exact le_trans (mul_le_mul_of_nonneg_left l (by grind)) (by rw [e]; exact le_refl _)

theorem monot {u : Nat → R} (q : ∀ i, u i ≤ u (i+1)) {n m : Nat} (l : n ≤ m) :
    u n ≤ u m := by
  induction m with
  | zero => rw [show n=0 by omega]; exact le_refl _
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]; exact le_refl _
    exact le_trans (ih (by omega)) (q m)

theorem lowerSlope (h : ∀ i, 0 ≤ v i) (hr : 0 ≤ r)
    (e : Expansion (coef v) f) (n : Nat) :
    Moments.partialSum (terms v r) n * f 0 r ≤ r * f 1 r := by
  have hn : ∀ i, 0 ≤ terms v r i := fun i => (unit hr (h i)).1
  have q : ∀ i, Moments.partialSum (terms v r) i ≤ Moments.partialSum (terms v r) (i+1) := by
    intro i; have := hn i; rw [Moments.partialSum]; grind
  have z : ∀ i, coef v r i 0 ≤ coef v r (i+1) 0 := by
    intro i
    have := mul_le_mul_of_nonneg_left (factor_one h hr i) (coef_nn h hr i 0)
    rw [coef]; grind
  by_cases p : 0 < Moments.partialSum (terms v r) n
  · apply mulSup (e r hr 0).2 p
    intro m
    let j := n+m
    have a := monot q (show n ≤ j by unfold j; omega)
    have b := monot (u:=fun i => coef v r i 0) z (show m ≤ j by unfold j; omega)
    have l := Count.product (sum_nn (fun i _ => hn i)) (coef_nn h hr m 0) a b
    rw [finiteSlope h hr j] at l
    exact le_trans l (mul_le_mul_of_nonneg_left ((e r hr 1).1 j) hr)
  have g := sum_nn (n:=n) (x:=terms v r) (fun i _ => hn i)
  have y := mul_nonneg hr (le_trans (coef_nn h hr n 1) ((e r hr 1).1 n))
  rw [show Moments.partialSum (terms v r) n = 0 by grind]
  grind

theorem slopeSum (h : ∀ i, 0 ≤ v i) (hr : 0 < r)
    (e : Expansion (coef v) f) (rel : t * f 0 r = r * f 1 r) :
    SumAt v r t := by
  have nr : 0 ≤ r := by grind
  have pos : 0 < f 0 r := lt_of_lt_of_le zero_lt_one ((e r nr 0).1 0)
  constructor
  · intro n
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [rel]
    exact lowerSlope h nr e n
  intro c hc
  apply (mul_le_mul_iff_of_pos_right pos).mp
  rw [rel]
  apply mulSup (e r nr 1).2 hr
  intro n
  rw [←finiteSlope h nr n]
  exact Count.product (sum_nn (x:=terms v r) (fun i _ => (unit nr (h i)).1))
    (coef_nn h nr n 0) (hc n) ((e r nr 0).1 n)

theorem massOfJet (h : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (e : Expansion (coef v) f)
    (p : 0 < x.v) (id : x.d * f 0 r = x.v * f 1 r)
    (u : AtMost r a x) (q : a ≤ 4) : Mass v r := by
  have pos : 0 < f 0 r := lt_of_lt_of_le zero_lt_one ((e r hr 0).1 0)
  have m := mul_le_mul_of_nonneg_right (u.relax q).2 (show 0 ≤ f 0 r by grind)
  have up : r * f 1 r ≤ 4 * f 0 r := by
    apply (mul_le_mul_iff_of_pos_left p).mp
    have eq : x.v * (r*f 1 r) = (r*x.d)*f 0 r := by grind
    rw [eq]; grind
  intro n
  exact (mul_le_mul_iff_of_pos_right pos).mp (le_trans (lowerSlope h hr e n) up)

#print axioms slopeSum
#print axioms massOfJet

end High
