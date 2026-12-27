import CoexistCert
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {z : Params R} {r q u m p : R}

/-- Order preservation for affine tests against the spectral average of
(1+r t)⁻¹. The measure has mass m and mean p. -/
def Stieltjes (m p r u : R) :=
  ∀ A B C : R, (∀ t : R, 0 ≤ t → (A+B*t)*(1+r*t) ≤ C) →
     (A+B*p)*m ≤ C*u

theorem jensen (a : Stieltjes m p r u) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    m ≤ (1+r*p)*u := by
  have d := mul_nonneg hr hp
  have x := a (1+2*r*p) (-r) ((1+r*p)^2) (by
    intro t ht
    have := sq_nonneg (a:=r*(p-t))
    grind)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 1+r*p by grind)).mp
  grind

theorem stPos (a : Stieltjes m p r u) (hm : 0 < m) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    0 < u := by
  have x := jensen a hr hp
  have d := mul_nonneg hr hp
  by_cases g : 0 < u
  · exact g
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+r*p by grind) (show u ≤ 0 by grind)
  grind

theorem frac {n : R} (h : 0 < n) : 0 < 1/n := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos zero_lt_one (inv_pos_iff.mpr h)

theorem spPos (a : Cert z) : 0 < z.p := lt_trans (frac (by grind)) a.sp
theorem halfPos : (0:R) < 1/2 := frac (by grind)

theorem firstBound (a : Cert z) (b : q ≤ z.n*z.t+1/z.n) :
    q*z.p < (1:R)/2*z.m*(1/12) ∧ q < (1:R)/2*z.m := by
  have i := spPos a
  have j := mul_pos halfPos a.m
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (le_of_lt i)) a.first
  have t := mul_lt_mul_of_pos_left a.sp j
  exact ⟨l,(mul_lt_mul_iff_of_pos_right i).mp (lt_trans l t)⟩

def mean (P S W u v r : R) := P + S*u + (1:R)/2*(S+(1:R)/2*r*W*u)*v
def initial (z : Params R) := (1:R)/2+z.m+(1:R)/2*z.n

structure Rate (z : Params R) (r M : R) where
  P : R
  S : R
  W : R
  u : R
  v : R
  path : 1/2+r*(1/24) ≤ P
  single : 1+r*(1/6) ≤ S
  pair : 1+r*(1/12) ≤ W
  short : Stieltjes z.m z.p r u
  longPos : 0 ≤ v
  formula : M = mean P S W u v r

variable {M : R}

theorem Rate.low (d : Rate z r M) (a : Cert z) (hr : 0 ≤ r) :
    z.m ≤ d.S*d.u ∧ 0 < d.u ∧ 1 ≤ d.S ∧ 1 ≤ d.W := by
  have l := jensen d.short hr (le_of_lt (spPos a))
  have hi := stPos d.short a.m hr (le_of_lt (spPos a))
  have s := d.single
  have w := d.pair
  have := mul_nonneg hr (le_of_lt (frac (show (0:R)<6 by grind)))
  have := mul_nonneg hr (le_of_lt (frac (show (0:R)<12 by grind)))
  have := mul_le_mul_of_nonneg_left (le_of_lt a.ps) hr
  exact ⟨le_trans l (mul_le_mul_of_nonneg_right (by grind) (le_of_lt hi)),hi,by grind,by grind⟩

theorem Rate.high (d : Rate z r M) (a : Cert z) (hr : 0 ≤ r) : 1/2+r*(1/24) ≤ M := by
  obtain ⟨lo,up,si,wi⟩ := d.low a hr
  have m := a.m
  have f := le_of_lt (halfPos (R:=R))
  have t := mul_nonneg (mul_nonneg (mul_nonneg f hr) (show 0 ≤ d.W by grind)) (le_of_lt up)
  have j := mul_nonneg (mul_nonneg f (show 0 ≤ d.S+(1:R)/2*r*d.W*d.u by grind)) d.longPos
  have := d.path
  rw [d.formula,mean]
  grind

theorem Rate.start (d : Rate z r M) (a : Cert z) (hr : 0 < r)
    (hn : 0 ≤ q) (b : q ≤ z.n*z.t+1/z.n) (tail : Stieltjes z.n q r d.v) :
    initial z < M := by
  have h := le_of_lt hr
  obtain ⟨lo,up,si,wi⟩ := d.low a h
  obtain ⟨first,second⟩ := firstBound a b
  have s := jensen d.short h (le_of_lt (spPos a))
  have l : q*(1+r*z.p) ≤ (1:R)/2*z.m*d.W := by
    have := mul_le_mul_of_nonneg_left (le_of_lt first) h
    have := mul_le_mul_of_nonneg_left d.pair (le_of_lt (mul_pos halfPos a.m))
    grind
  have t : q ≤ (1:R)/2*d.W*d.u := by
    have := mul_nonneg h (le_of_lt (spPos a))
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+r*z.p by grind)).mp
    have := mul_le_mul_of_nonneg_left s (mul_nonneg (le_of_lt halfPos) (show 0 ≤ d.W by grind))
    grind
  have j : 1+r*q ≤ d.S+(1:R)/2*r*d.W*d.u := by
    have := mul_le_mul_of_nonneg_left t h
    grind
  have y := le_trans (jensen tail h hn) (mul_le_mul_of_nonneg_right j d.longPos)
  have := mul_le_mul_of_nonneg_left y (le_of_lt halfPos)
  have := mul_pos hr (frac (show (0:R)<24 by grind))
  have := d.path
  rw [d.formula,mean,initial]
  grind
#print axioms Rate.start
end Coexist
