import AngleLocal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r q : R} {F P S V W x y : Jet R}
variable {r K L m q : R} {P S V W X Y : R → Jet R}

def Supports (q : R) (A : R → Jet R) := (A 0).v ≤ q*(A 0).d

theorem evolve (hc : CompleteUnit R) (hq : 0 ≤ q) (p : PathFactor S)
    (start : Supports q S) (hr : 0 ≤ r) : (S r).v ≤ (q+r)*(S r).d := by
  unfold Supports at start
  have der := (((D.const q).add D.id).mul p.twice).sub p.diff
  have low := der.rising hc (by grind) (by
    intro t ht
    have := mul_nonneg (show 0 ≤ q+t by grind) (p.signs t ht).2.2
    try dsimp only
    grind) hr
  try dsimp only at low
  grind

theorem decay (hc : CompleteUnit R) (hq : 0 ≤ q) (d : Curve X)
    (start : 0 ≤ (X 0).v+q*(X 0).d)
    (data : ∀ r, 0 ≤ r → Tail (X r)) (hr : 0 ≤ r) : 0 ≤ (X r).v+(q+r)*(X r).d := by
  have der := d.diff.add (((D.const q).add D.id).mul d.twice)
  apply der.noDip hc (by grind) _ hr
  intro z l h
  try dsimp only at h ⊢
  have t := data z l
  have v := t.nn
  have u : (X z).d < 0 := by
    by_cases p : 0 ≤ (X z).d
    · have := mul_nonneg (show 0 ≤ q+z by grind) p
      grind
    grind
  have p := mul_pos_of_neg_of_neg u h
  have b := mul_le_mul_of_nonneg_left t.moment (show 0 ≤ q+z by grind)
  have key : 0 < (X z).v*(2*(X z).d+(q+z)*(X z).dd) := by grind
  by_cases bad : 2*(X z).d+(q+z)*(X z).dd ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos v bad
    grind
  grind

theorem criterion (hc : CompleteUnit R) (hq : 0 ≤ q)
    (p : PathMean P) (s : PathFactor S) (v : PathFactor V)
    (w : PathFactor W) (pv : ∀ r, 0 ≤ r → 0 < (V r).v)
    (i : Supports q S) (j : Supports q V) (k : Supports q W)
    (x : Response X) (y : Response Y)
    (low : 0 ≤ (X 0).v+q*(X 0).d) : Unimodal (profile P S V W X Y) := by
  let B := strand V W X
  let M := profile P S V W X Y
  have db : Curve B := v.toCurve.strand w.toCurve x.toCurve
  have dm : Curve M := p.toCurve.mean s.toCurve v.toCurve w.toCurve x.toCurve y.toCurve
  have all (r : R) (hr : 0 ≤ r) :
      0 < (B r).v ∧ 0 < twist (B r) (M r) ∧ r ≤ 24*val M r := by
    have a := shapeAll hc s.toCurve s.atZero s.signs hr
    have b := shapeAll hc v.toCurve v.atZero v.signs hr
    have c := shapeAll hc w.toCurve w.atZero w.signs hr
    have t := x.tail r hr
    have h := decay hc hq x.toCurve low x.tail hr
    have l := mul_nonneg hq t.dec
    exact localProof hr (p.pos r hr).1 (p.pos r hr).2 (p.growing r hr) a b c
      (pv r hr) t (y.tail r hr) (by grind)
      (slope a.inc (evolve hc hq s i hr) t h)
      (slope b.inc (evolve hc hq v j hr) t h)
      (slope c.inc (evolve hc hq w k hr) t h)
  have bp (r : R) (hr : 0 ≤ r) := (all r hr).1
  have good (r : R) (hr : 0 ≤ r) := (all r hr).2.1
  have high (r : R) (hr : 0 ≤ r) := (all r hr).2.2
  have rise (a b : R) (lo : 0 ≤ a) (ab : a < b) : sq B a*grad M a < sq B b*grad M b := by
    apply (gain db dm).strict hc lo ab
    intro t l _
    have nn := le_trans lo (le_of_lt l)
    exact mul_pos (bp t nn) (good t nn)
  have pos2 (r : R) (hr : 0 ≤ r) : 0 ≤ sq B r := le_of_lt (mul_pos (bp r hr) (bp r hr))
  exact ⟨unique dm.diff hc high pos2 rise,fun a b => oneZero (a:=a) (b:=b) rise,
    fun a l => positiveAtZeroDerivative (bp a l) (good a l)⟩

theorem mass (hq : 0 ≤ q) (hk : 0 < K) (hm : 0 < m)
    (cap : 3*q*K*L^2 ≤ 8) {d : R} (tail : 3*K*(-d) ≤ 3*K*m^2*L-2*m^3) :
    0 ≤ m+q*d := by
  have sm := mul_nonneg hq (sq_nonneg (a:=4*m-3*K*L))
  have h1 := mul_le_mul_of_nonneg_left cap (le_of_lt hk)
  have h2 := mul_le_mul_of_nonneg_left
    (show 24*q*K*m*L-16*q*m^2 ≤ 24*K by grind) (le_of_lt hm)
  have h3 := mul_le_mul_of_nonneg_left tail hq
  apply YLow.cancel hk
  grind

theorem geometry {T : Type} (hc : CompleteUnit R) (hq : 0 ≤ q)
    (p : Green.Arm T R) (d : p.Geometry K L) (cap : 3*q*K*L^2 ≤ 8) :
    0 ≤ (p.X 0).v+q*(p.X 0).d := by
  obtain ⟨g,F,h,i⟩ := d
  have upper := Geo.upper hc h i
  apply mass hq h.pos h.total cap
  change 3*K*(-(-p.loss 0)) ≤ 3*K*p.mass^2*L-2*p.mass^3
  grind

#print axioms criterion
#print axioms geometry
end Short.Angle
