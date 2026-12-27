import LowArm
import LowCross
import LowSeries
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

theorem ratioExists (s : 1 ≤ S.v) : ∃ l, S.d = l*S.v := by
  have sn : S.v ≠ 0 := by grind
  refine ⟨S.d*S.v⁻¹,?_⟩
  rw [Semiring.mul_assoc,Field.inv_mul_cancel sn]
  grind

theorem weightedMass {z : R} (hz : z^3 = c)
    (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    x.v < 30*K ∧ z*y.v < 30*K := by
  obtain ⟨hx,_,_,_,hy⟩ := massBounds g p a b stat
  refine ⟨hx,?_⟩
  by_cases h : 30*K ≤ z*y.v
  · have hn : 0 ≤ 30*K := by have := g.nn; grind
    have t := product hn hn h h
    have t1 := product hn (mul_nonneg hn hn) h t
    have h2 := congrArg (fun s => s*y.v^3) hz
    dsimp at h2
    grind
  grind

/-- Pointwise low-rate conclusion. The cube form does not need a cube root. -/
theorem low (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    x.v < 30*K ∧ c*y.v^3 < (30*K)^3 ∧ -x.d < 8000*K^2 ∧
    (mean r P S V W x y).v ≤ 4000*K ∧
    ((mean r P S V W x y).dd ≤ 0 → y.v < 40*K ∧ 1 ≤ 1000000000000*c*K^3) := by
  obtain ⟨hx,_,dx,_,hy⟩ := massBounds g p a b stat
  obtain ⟨l,h⟩ := ratioExists p.s0
  exact ⟨hx,hy,dx,meanBound g p a b stat,lengthBound g p a b h stat⟩

theorem lowSeries {b : R} {Cb Sb Sc : Jet R} (g : Regime K r c) (hb : b ≤ 1)
    (off : Offset K P) (s : Segment K 1 S)
    (cb : Segment K 1 Cb) (sb : Segment K b Sb) (sc : Segment K c Sc)
    (a : Arm K r x) (ay : Arm K r y)
    (stat : (mean r P S (times Cb Sc) (times Sb Sc) x y).d = 0) :
    (mean r P S (times Cb Sc) (times Sb Sc) x y).v ≤ 4000*K ∧
    ((mean r P S (times Cb Sc) (times Sb Sc) x y).dd ≤ 0 →
      1 ≤ 1000000000000*c*K^3) := by
  have p := pathFromSeries g.nn hb off s cb sb sc
  obtain ⟨_,_,_,m,h⟩ := low g p a ay stat
  exact ⟨m,fun hh => (h hh).2⟩

theorem intervalUp {P S x : Jet R}
    (p1 : 0 ≤ P.d) (p2 : 1 ≤ 360*P.dd)
    (s0 : 1 ≤ S.v) (s1 : 0 ≤ S.d) (s2 : 0 ≤ S.dd)
    (hx : Tail x) (stat : (interval P S x).d = 0) :
    0 < (interval P S x).dd := by
  obtain ⟨l,h⟩ := ratioExists s0
  have sp : 0 < S.v := by grind
  have hl : 0 ≤ l := by apply cancel sp; grind
  exact intervalStrict p1 p2 (by grind) s2 hl h hx stat

end YLow
#print axioms YLow.low
#print axioms YLow.weightedMass
#print axioms YLow.lowSeries
#print axioms YLow.intervalUp

open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

theorem lowFromData {b : R} {Cb Sb Sc : Jet R}
    (g : Regime K r c) (hr : 0 < r) (hb : b ≤ 1)
    (off : Offset K P) (s : Segment K 1 S)
    (cb : Segment K 1 Cb) (sb : Segment K b Sb) (sc : Segment K c Sc)
    (sx : Spectral r x) (tx : Spatial K x) (sy : Spectral r y) (ty : Spatial K y)
    (stat : (mean r P S (times Cb Sc) (times Sb Sc) x y).d = 0) :
    (mean r P S (times Cb Sc) (times Sb Sc) x y).v ≤ 4000*K ∧
    ((mean r P S (times Cb Sc) (times Sb Sc) x y).dd ≤ 0 →
      1 ≤ 1000000000000*c*K^3) :=
  lowSeries g hb off s cb sb sc (armFromData g.nn hr sx tx) (armFromData g.nn hr sy ty) stat
end YLow
#print axioms YLow.lowFromData
