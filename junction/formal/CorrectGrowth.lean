import CorrectJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
structure Bounds (T G Y : R → Jet R) (B b h C d σ : R) : Prop where
  cp : 1 ≤ C
  dp : 0 < d
  hp : 0 < h
  init : B ≤ C*σ*d
  tm : ∀ r, 0 ≤ r → r ≤ b → 0 ≤ (T r).d
  low : ∀ r, 0 < r → r < b → d*(2*r-C*h) ≤ num2 G Y B r
  mixed : ∀ r, 0 < r → r < b →
    0 ≤ 2*num1 G Y B r*(T r).d+num G Y B r*(T r).dd
  strict : ∀ r, 0 < r → r < b → 2*r<C*h →
    d^2 ≤ C*(2*num1 G Y B r*(T r).d+num G Y B r*(T r).dd)

namespace Picture
variable (m : Picture J Z T G Y a b y B)
include m

theorem yp1 (hc : CompleteUnit R) (l : 0 ≤ r) (u : r ≤ b) : 1 ≤ (Y r).v := by
  rw [←m.y0]
  apply monotone hc m.yc.diff (le_refl _) l
  intro t p q
  apply le_trans m.yd
  apply monotone hc m.yc.twice (le_refl _) (le_of_lt p)
  intro x i j
  exact m.ydd x (le_of_lt i) (le_trans (le_of_lt j) (le_trans (le_of_lt q) u))

theorem pp (l : 0 ≤ r) (u : r ≤ b) : 0 < pref T y r := by
  rw [pref,Field.div_eq_mul_inv]
  exact mul_pos m.yp (inv_pos_iff.mpr (m.dp r l u).1)

theorem riseJ (hc : CompleteUnit R) (l : 0 ≤ r) (u : r ≤ b) :
    pref T y r*num2 G Y B r+(pref T y r)^2*
    (2*num1 G Y B r*(T r).d+num G Y B r*(T r).dd) ≤ (J r).dd := by
  have i := m.yp1 hc l u
  have := mul_nonneg l (m.gp r l u)
  have := mul_pos m.bp (show 0 < (Y r).v by grind)
  have np : 0 ≤ num G Y B r := by unfold num; grind
  have p := le_of_lt (m.pp l u)
  have := mul_nonneg (mul_nonneg (mul_nonneg p p) (mul_nonneg p np))
    (sq_nonneg (a:=(T r).d))
  obtain ⟨q,f⟩ := m.jets l u
  rw [f,q,m.factor l u]
  grind

theorem growth (hc : CompleteUnit R) (q : Bounds T G Y B b h C d σ) :
    Growth J (fun r => d*pref T y r) b C h σ := by
  have l := le_trans m.lo (le_of_lt m.lt)
  have cp : 0 < C := by have := q.cp; grind
  refine ⟨q.cp,q.hp,fun _ i j => mul_pos q.dp (m.pp i j),?_,?_,?_,?_⟩
  · intro r s i j k
    have u := m.dp r i (le_trans j k)
    have v := m.dp s (le_trans i j) k
    have a : (T r).v ≤ (T s).v :=
      monotone hc m.tc.diff i j (fun t p h => q.tm _ (le_trans i (le_of_lt p)) (le_trans (le_of_lt h) k))
    have t := mul_le_mul_of_nonneg_left a (le_of_lt m.yp)
    apply mul_le_mul_of_nonneg_left _ (le_of_lt q.dp)
    apply (mul_le_mul_iff_of_pos_left u.1).mp
    have f : den T y r*pref T y r=y := ratio u.1
    have e : den T y s*pref T y s=y := ratio v.1
    have := mul_le_mul_of_nonneg_right (show den T y s ≤ den T y r by unfold den; grind)
      (le_of_lt (m.pp (le_trans i j) k))
    grind
  · have e : den T y 0*pref T y 0=y := ratio (m.dp 0 (le_refl _) l).1
    rw [show den T y 0=1 by unfold den; rw [m.t0]; grind] at e
    have := mul_le_mul_of_nonneg_left q.init (le_of_lt m.yp)
    rw [Semiring.one_mul] at e; rw [m.start,e]; grind
  · intro r i j
    have p := le_of_lt (m.pp (le_of_lt i) (le_of_lt j))
    have := mul_le_mul_of_nonneg_left (q.low r i j) p
    have := mul_nonneg (sq_nonneg (a:=pref T y r)) (q.mixed r i j)
    have := m.riseJ hc (le_of_lt i) (le_of_lt j)
    grind
  intro r i j t
  have p := le_of_lt (m.pp (le_of_lt i) (le_of_lt j))
  have := mul_le_mul_of_nonneg_left (q.low r i j) (mul_nonneg (le_of_lt cp) p)
  have := mul_le_mul_of_nonneg_left (q.strict r i j t) (sq_nonneg (a:=pref T y r))
  have := mul_le_mul_of_nonneg_left (m.riseJ hc (le_of_lt i) (le_of_lt j)) (le_of_lt cp)
  grind
#print axioms growth
end Picture
end Correct
