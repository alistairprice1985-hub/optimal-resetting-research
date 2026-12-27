import High
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Moments

/-- Logarithmic derivative contribution of 1+rt. -/
def contribution (r t : R) := r*t/(1+r*t)

theorem clearContrib (hr : 0 ≤ r) (ht : 0 ≤ t) :
    contribution r t*(1+r*t) = r*t := by
  have p := mul_nonneg hr ht
  unfold contribution
  rw [Field.div_eq_mul_inv]
  have := Field.inv_mul_cancel (a:=1+r*t) (by grind)
  grind

theorem unit (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ contribution r t ∧ contribution r t ≤ 1 ∧ contribution r t ≤ r*t := by
  have p := mul_nonneg hr ht
  have e := clearContrib hr ht
  have q : 0 < 1+r*t := by grind
  have u := (mul_le_mul_iff_of_pos_right q).mp
    (show 0*(1+r*t) ≤ contribution r t*(1+r*t) by grind)
  have := mul_nonneg u p
  exact ⟨u,(mul_le_mul_iff_of_pos_right q).mp (by grind),by grind⟩

theorem termMono (hr : 0 ≤ r) (hs : r ≤ s) (ht : 0 ≤ t) :
    contribution r t ≤ contribution s t := by
  have p := mul_nonneg hr ht
  have q := mul_le_mul_of_nonneg_right hs ht
  apply (mul_le_mul_iff_of_pos_right (show 0 < 1+s*t by grind)).mp
  rw [clearContrib (show 0 ≤ s by grind) ht]
  have j := clearContrib hr ht
  have u := mul_le_mul_of_nonneg_right (unit hr ht).2.1 (show 0 ≤ s*t-r*t by grind)
  grind

theorem termStrict (hr : 0 ≤ r) (hs : r < s) (ht : 0 < t) :
    contribution r t < contribution s t := by
  have nn : 0 ≤ t := by grind
  have p := mul_nonneg hr nn
  have q := mul_lt_mul_of_pos_right hs ht
  apply (mul_lt_mul_iff_of_pos_right (show 0 < 1+s*t by grind)).mp
  rw [clearContrib (show 0 ≤ s by grind) nn]
  have j := clearContrib hr nn
  have z : contribution r t < 1 :=
    (mul_lt_mul_iff_of_pos_right (show 0 < 1+r*t by grind)).mp (by grind)
  have u := mul_lt_mul_of_pos_right z (show 0 < s*t-r*t by grind)
  grind

theorem termRatio (hr : 0 ≤ r) (hs : r ≤ s) (ht : 0 ≤ t) :
    r*contribution s t ≤ s*contribution r t := by
  have p := mul_nonneg hr ht
  have sn : 0 ≤ s := by grind
  have q := mul_le_mul_of_nonneg_right hs ht
  have j := congrArg (fun x => s*x) (clearContrib hr ht)
  have k := congrArg (fun x => r*x) (clearContrib sn ht)
  have u := mul_nonneg (mul_nonneg hr (unit sn ht).1) (show 0 ≤ s*t-r*t by grind)
  apply (mul_le_mul_iff_of_pos_right (show 0 < 1+r*t by grind)).mp
  grind

def SumAt (v : Nat → R) (r b : R) :=
  (∀ n, Moments.partialSum (fun i => contribution r (v i)) n ≤ b) ∧
   ∀ c, (∀ n, Moments.partialSum (fun i => contribution r (v i)) n ≤ c) → b ≤ c

/-- The merged reciprocal Dirichlet spectrum of the two path pieces.
    The trace bound and the first three reciprocal lower bounds
    are analytic inputs. -/
structure Spectrum (K : R) (v : Nat → R) (F : R → R) : Prop where
  positive : ∀ i, 0 < v i
  trace : ∀ n, Moments.partialSum v n ≤ K
  three : ∀ i, i < 3 → 1 ≤ 384*v i
  sum : ∀ r, 0 ≤ r → SumAt v r (F r)

variable {v : Nat → R} {F : R → R}

theorem Spectrum.traceBound (h : Spectrum K v F) (hr : 0 ≤ r) :
    0 ≤ F r ∧ F r ≤ r*K := by
  refine ⟨(h.sum r hr).1 0,(h.sum r hr).2 _ ?_⟩
  intro n
  have j := mul_le_mul_of_nonneg_left (h.trace n) hr
  rw [←Count.sum_scale] at j
  exact le_trans (Count.sum_mono (fun i _ => (unit hr
    (show 0 ≤ v i by have := h.positive i; grind)).2.2)) j

theorem Spectrum.mono (h : Spectrum K v F) (hr : 0 ≤ r) (e : r ≤ s) :
    F r ≤ F s := by
  apply (h.sum r hr).2
  intro n
  exact le_trans (Count.sum_mono (fun i _ => termMono hr e
    (show 0 ≤ v i by have := h.positive i; grind))) ((h.sum s (by grind)).1 n)

theorem Spectrum.strict (h : Spectrum K v F) (hr : 0 ≤ r) (e : r < s) :
    F r < F s := by
  have d := termStrict hr e (h.positive 0)
  have v1 := h.mono hr (show r ≤ s by grind)
  have aux : F r ≤ F s-(contribution s (v 0)-contribution r (v 0)) := by
    apply (h.sum r hr).2
    intro n
    have t := (h.sum s (by grind)).1 (n+1)
    rw [Count.sum_head] at t
    have q := Count.sum_mono (n:=n)
      (x:=fun i => contribution r (v (i+1))) (y:=fun i => contribution s (v (i+1)))
      (fun i _ => termMono hr (show r ≤ s by grind) (by have := h.positive (i+1); grind))
    cases n with
    | zero =>
      simp only [Moments.partialSum] at t ⊢
      have := (unit hr (show 0 ≤ v 0 by have := h.positive 0; grind)).1
      grind
    | succ n =>
      rw [Count.sum_head]
      have p := (unit hr (show 0 ≤ v (n+1) by have := h.positive (n+1); grind)).1
      rw [Moments.partialSum] at q
      grind
  grind

theorem Spectrum.ratio (h : Spectrum K v F) (hr : 0 < r) (e : r ≤ s) :
    r*F s ≤ s*F r := by
  have nr : 0 ≤ r := by grind
  have w := Field.inv_mul_cancel (a:=r) (by grind)
  have wr : r*(s*F r*r⁻¹) = s*F r := by grind
  have q : F s ≤ (s*F r)*r⁻¹ := by
    apply (h.sum s (by grind)).2
    intro n
    have u := mul_le_mul_of_nonneg_left ((h.sum r nr).1 n) (show 0 ≤ s by grind)
    rw [←Count.sum_scale] at u
    apply (mul_le_mul_iff_of_pos_left hr).mp
    rw [←Count.sum_scale]
    rw [wr]
    apply le_trans _ u
    apply Count.sum_mono
    intro i _
    exact termRatio nr e (by have := h.positive i; grind)
  have z := mul_le_mul_of_nonneg_left q nr
  rw [wr] at z
  grind

theorem Spectrum.large (h : Spectrum K v F) : 3 ≤ 2*F 384 := by
  have e : ∀ i, i < 3 → 1 ≤ 2*contribution 384 (v i) := by
    intro i hi
    have p := h.three i hi
    have := clearContrib (show (0:R) ≤ 384 by grind)
      (show 0 ≤ v i by have := h.positive i; grind)
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+384*v i by grind)).mp
    grind
  have b := (h.sum 384 (by grind)).1 3
  have t := e 0 (by omega)
  have t1 := e 1 (by omega)
  have t2 := e 2 (by omega)
  simp only [Moments.partialSum] at b
  grind

end High
