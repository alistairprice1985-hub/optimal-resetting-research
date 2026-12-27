import AsymWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {r q : R}
theorem spPos (a : Witness w H z) : 0 < z.p := lt_trans w.ha a.sp


theorem firstBound (a : Witness w H z) (b : q ≤ z.n*z.t+1/z.n) :
    q*z.p < w.b*z.m*w.A ∧ q < w.b*z.m := by
  have i := spPos a
  have j := mul_pos w.hb a.m
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (le_of_lt i)) a.first
  have t := mul_lt_mul_of_pos_left a.sp j
  exact ⟨l,(mul_lt_mul_iff_of_pos_right i).mp (lt_trans l t)⟩

def mean (P S T W u v r : R) := P+S*u+(T+r*W*u)*v
def initial (w : Point R) (z : Params R) := (1:R)/2+z.m+w.c*z.n

structure Rate (w : Point R) (z : Params R) (r M : R) where
  P : R
  S : R
  T : R
  W : R
  u : R
  v : R
  path : 1/2+r*(1/24) ≤ P
  single : 1+r*(1/6) ≤ S
  base : w.c ≤ T
  pair : w.c*w.b*(1+r*w.A) ≤ W
  short : Stieltjes z.m z.p r u
  longPos : 0 ≤ v
  formula : M = mean P S T W u v r

variable {M : R}

theorem Rate.low (d : Rate w z r M) (a : Witness w H z) (hr : 0 ≤ r) :
    z.m ≤ d.S*d.u ∧ 0 < d.u ∧ 0 ≤ d.T ∧ 0 ≤ d.W := by
  have l := jensen d.short hr (le_of_lt (spPos a))
  have hi := stPos d.short a.m hr (le_of_lt (spPos a))
  have s := d.single
  have := mul_le_mul_of_nonneg_left (le_of_lt a.ps) hr
  have := mul_nonneg hr (le_of_lt w.ha)
  exact ⟨le_trans l (mul_le_mul_of_nonneg_right (by grind) (le_of_lt hi)),hi,
    le_trans (le_of_lt w.hc) d.base,
    le_trans (mul_nonneg (le_of_lt (mul_pos w.hc w.hb)) (by grind)) d.pair⟩

theorem Rate.high (d : Rate w z r M) (a : Witness w H z) (hr : 0 ≤ r) : 1/2+r*(1/24) ≤ M := by
  obtain ⟨lo,up,si,wi⟩ := d.low a hr
  have m := a.m
  have t := mul_nonneg (mul_nonneg hr wi) (le_of_lt up)
  have j := mul_nonneg (show 0 ≤ d.T+r*d.W*d.u by grind) d.longPos
  have := d.path
  rw [d.formula,mean]
  grind

theorem Rate.start (d : Rate w z r M) (a : Witness w H z) (hr : 0 < r)
    (hn : 0 ≤ q) (b : q ≤ z.n*z.t+1/z.n) (tail : Stieltjes z.n q r d.v) :
    initial w z < M := by
  have h := le_of_lt hr
  obtain ⟨lo,up,si,wi⟩ := d.low a h
  obtain ⟨first,second⟩ := firstBound a b
  have s := jensen d.short h (le_of_lt (spPos a))
  have l : q*(1+r*z.p) ≤ w.b*z.m*(1+r*w.A) := by
    have := mul_le_mul_of_nonneg_left (le_of_lt first) h
    grind
  have t : w.c*q ≤ d.W*d.u := by
    have := mul_nonneg h (le_of_lt (spPos a))
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+r*z.p by grind)).mp
    have := mul_le_mul_of_nonneg_left s wi
    have := mul_le_mul_of_nonneg_left l (le_of_lt w.hc)
    have := mul_le_mul_of_nonneg_right d.pair (le_of_lt a.m)
    grind
  have j : w.c*(1+r*q) ≤ d.T+r*d.W*d.u := by
    have := mul_le_mul_of_nonneg_left t h
    have := d.base
    grind
  have := mul_le_mul_of_nonneg_left (jensen tail h hn) (le_of_lt w.hc)
  have := mul_le_mul_of_nonneg_right j d.longPos
  have := mul_pos hr (frac (show (0:R)<24 by grind))
  have := d.path
  rw [d.formula,mean,initial]
  grind
#print axioms Rate.start
end Asym
