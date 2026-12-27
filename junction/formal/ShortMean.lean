import Short
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

/-- Second derivative after multiplication by a positive integrating factor. -/
def twist (B A : Jet R) := B.v*A.dd+2*B.d*A.d

theorem twistMul (a : Shape r F) (b : Shape r B) (t : Tail x)
    (prod : 0 ≤ (B.d*x.v+B.v*x.d)*(F.d*x.v+F.v*x.d)) :
    0 ≤ twist B (times F x) := by
  have h1 := mul_le_mul_of_nonneg_left t.moment (mul_nonneg b.nonneg a.nonneg)
  have h2 := mul_nonneg (mul_nonneg b.nonneg a.convex) (sq_nonneg (a:=x.v))
  by_cases z : x.v=0
  · have z' := Tail_zero t z
    have h := mul_nonneg (mul_nonneg b.nonneg a.nonneg) t.cvx
    simp only [twist,times,z,z']
    grind
  have xp : 0 < x.v := by have := t.nn; grind
  apply YLow.cancel xp
  simp only [twist,times]
  grind

theorem twistSquare (b : Shape r B) (t : Tail y) : 0 ≤ twist B (times B y) := by
  apply twistMul b b t
  have := sq_nonneg (a:=B.d*y.v+B.v*y.d)
  grind

theorem twistAdd (F B S : Jet R) :
    twist B (YLow.add F S) = twist B F + twist B S := by
  simp only [twist,YLow.add]
  grind

theorem junctionPos (hr : 0 ≤ r) (pos : 0 < V.v)
    (w : Shape r W) (b : Small r x) : 0 < (junction r V W x).v := by
  have := (armShape hr w b).nonneg
  unfold junction
  simp only [YLow.add]
  grind

theorem twistMean (hr : 0 ≤ r) (p1 : 0 ≤ P.d) (p2 : 0 < P.dd)
    (s : Shape r S) (v : Shape r V) (w : Shape r W) (pv : 0 < V.v)
    (a : Small r x) (b : Tail y) :
    0 < twist (junction r V W x) (YLow.mean r P S V W x y) := by
  have b1 := junctionShape hr v w a
  have bp := junctionPos hr pv w a
  have l := twistMul s b1 a.toTail (mul_nonneg (b1.mulSlope a) (s.mulSlope a))
  have rr := twistSquare b1 b
  have pp : 0 < twist (junction r V W x) P := by
    have := mul_pos bp p2
    have := mul_nonneg b1.inc p1
    unfold twist
    grind
  unfold YLow.mean YLow.interval
  rw [twistAdd, twistAdd]
  grind

theorem swap (r : R) (P S V W x y : Jet R) :
    YLow.mean r P S V W x y = YLow.mean r P V S W y x := by
  simp only [YLow.mean,YLow.interval,junction,times,YLow.add,rate]
  congr 1 <;> grind

theorem positiveAtZeroDerivative {M B : Jet R} (hb : 0 < B.v)
    (h : 0 < twist B M) (d : M.d=0) : 0 < M.dd := by
  unfold twist at h
  rw [d] at h
  apply Classical.byContradiction
  intro hn
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B.v by grind) (show M.dd ≤ 0 by grind)
  grind

#print axioms twistMean
#print axioms swap
end Short
