import OpticCell
import OpticGrid
import OpticFloor
import OpticTerminal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
/-- Common optical sampling, normalization and small coefficient hypothesis.
Here d denotes bκ and y=exp(-2Δ). -/
structure Plan (p : Nat → R) (n : Nat) (d y : R) : Prop where
  costCap : 1024*cost p (n+1)≤1
  lower : 2≤3*d
  upper : d≤2
  yp : 0<y
  yc : y≤1

def first (p : Nat → R) (n : Nat) (d y : R) :=
  wave (d*(1+p 0)) ((grid p n).rate n y)
def density (p : Nat → R) (n : Nat) (d y : R) (k : Nat) :=
  (grid p n).finish n y k (first p n d y)

namespace Plan
variable (m : Plan p n d y)
include m
theorem good : (grid p n).Good n := (gridGood m.costCap).1
theorem normBound : 65≤100*(d*(1+p 0)) ∧ 100*(d*(1+p 0))≤210 := by
  obtain ⟨_,i,j⟩ := gridGood m.costCap
  have u := m.lower
  have v := m.upper
  have a := mul_le_mul_of_nonneg_left i (show 0≤d by grind)
  have b := mul_le_mul_of_nonneg_left j (show 0≤d by grind)
  grind
theorem start : Forward (first p n d y) ((grid p n).budget n) := by
  have q := m.good.rateCap (le_of_lt m.yp) m.yc
  exact waveInit m.normBound.1 m.normBound.2 ((grid p n).nn n) m.good.small q.1 q.2
theorem length (l : 1≤t) (h : t*y=1) (k : Nat) :
    let ξ := (grid p n).span n y t k (first p n d y)
    t^k-1≤8*ξ ∧ ξ≤t^k-1 := m.good.spanBounds (le_of_lt m.yp) m.yc m.start l h k
theorem endCap (k : Nat) : 0<density p n d y k ∧ density p n d y k≤4 := by
  have i : 0<y^k ∧ y^k≤1 := by
    induction k with
    | zero => rw [Semiring.pow_zero];exact ⟨zero_lt_one,le_refl _⟩
    | succ k ih =>
      rw [Semiring.pow_succ]
      have := mul_le_mul_of_nonneg_right ih.2 (le_of_lt m.yp)
      have := m.yc
      exact ⟨mul_pos ih.1 m.yp,by grind⟩
  have j := m.good.endBounds (le_of_lt m.yp) m.yc m.start k
  unfold density;grind
theorem terminal (e : Delay x y (L-1)) (k : Nat) (floor : 8*(L-1)≤h)
    (matchLoad : density p n d y k*s=h) :
    let f := grid p n
    let u := (f.exit k).reflect n (real y)
    let q := load (real L) (real ((gain u).re+s))
    (real 1+valP p (n+1) (real x)).re≤(1+p 0)*(gain (f.path k (real x) q)).re := by
  have j := m.endCap k
  have g : 2*(L-1)≤s := by
    apply (mul_le_mul_iff_of_pos_left j.1).mp
    rw [matchLoad]
    have := mul_le_mul_of_nonneg_right j.2 e.hp
    grind
  have r : mag (real x)≤1 := by rw [magReal e.xp];exact le_trans e.order e.yp
  rw [←gridValue m.costCap r,mulRe,realRe,realIm]
  have u := (gridGood m.costCap).2.1
  have := mul_le_mul_of_nonneg_left (m.good.terminal e k g) (show 0≤1+p 0 by grind)
  dsimp;grind
end Plan
#print axioms Plan.length
#print axioms Plan.terminal
end Optical
