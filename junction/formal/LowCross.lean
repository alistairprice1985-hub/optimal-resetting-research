import LowMean
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

variable {U : Jet R} {l : R}

structure UB (K c : R) (U : Jet R) : Prop where
  nn : 0 ≤ U.v
  len : c ≤ U.v
  size : U.v ≤ 124*c
  inc : 0 ≤ U.d
  first : U.d ≤ 250*K*U.v
  second : -(64000*K^2*U.v) ≤ U.dd

theorem junctionBound (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    UB K c (junction r V W x) := by
  obtain ⟨hx,_,dx,_⟩ := massBounds g p a b stat
  have h0 := mul_nonneg g.rate a.nn
  have w0 := mul_nonneg p.w0 h0
  have v0 := p.v0
  have v0' := g.len
  have hu : c ≤ (junction r V W x).v := by
    simp [junction,add,times,rate]
    grind
  have h1 : r*x.v ≤ 30 := by
    have := mul_le_mul_of_nonneg_left (show x.v ≤ 30*K by grind) g.rate
    have := g.low
    grind
  have h2 := a.bernstein
  have h3 : x.v+r*x.d ≤ 30*K := by
    have := mul_nonneg g.rate a.dec
    grind
  refine ⟨le_trans g.len hu,hu,?_,?_,?_,?_⟩
  · have t1 := mul_le_mul_of_nonneg_left h1 p.w0
    have t2 := p.w0u
    have t3 := p.v0u
    simp [junction,add,times,rate]
    grind
  · have t1 := mul_nonneg p.w1 h0
    have t2 := mul_nonneg p.w0 h2
    have t3 := p.v1
    simp [junction,add,times,rate]
    grind
  · have t1 := product p.w1 h0 p.w1u h1
    have t2 := product p.w0 h2 p.w0u h3
    have t3 := p.v1u
    have t4 := mul_le_mul_of_nonneg_left hu g.nn
    have t5 := mul_nonneg g.len g.nn
    simp [junction,add,times,rate] at *
    grind
  · have t1 := mul_nonneg p.w2 h0
    have t2 := mul_nonneg p.w1 h2
    have t3 := p.v2
    have t4 := mul_nonneg p.w0 (mul_nonneg g.rate a.cvx)
    have t5 := product p.w0 a.dec p.w0u (show -x.d ≤ 8000*K^2 by grind)
    have t6 := mul_le_mul_of_nonneg_left hu (sq_nonneg (a:=K))
    simp [junction,add,times,rate] at *
    grind

theorem armCross (_hk : 0 ≤ K) (hl : 0 ≤ l) (hlk : l ≤ K)
    (e : UB K c U) (b : Tail y) :
    U.v*(y.dd+502*K*y.d-64000*K^2*y.v) ≤ cross l (times U y) := by
  have t1 := mul_le_mul_of_nonneg_right e.second b.nn
  have t2 := mul_le_mul_of_nonneg_right e.first b.dec
  have t3 := mul_nonneg hl (mul_nonneg e.inc b.nn)
  have t4 := mul_le_mul_of_nonneg_right hlk (mul_nonneg e.nn b.dec)
  simp [cross,times]
  grind

theorem crossLower (hk : 0 ≤ K) (hl : 0 ≤ l) (hlk : l ≤ K)
    (e : UB K c U) (b : Tail y) :
    -(100000*K^2*U.v*y.v) ≤ cross l (times U y) := by
  have h := armCross hk hl hlk e b
  have t1 := mul_nonneg e.nn (b.square (126*K))
  have t2 := mul_nonneg e.nn (mul_nonneg hk b.dec)
  have t3 := mul_nonneg (sq_nonneg (a:=K)) (mul_nonneg e.nn b.nn)
  grind

theorem crossLarge (hk : 0 < K) (hl : 0 ≤ l) (hlk : l ≤ K)
    (e : UB K c U) (b : Arm K r y) (large : 40*K ≤ y.v) :
    0 ≤ cross l (times U y) := by
  have kn : 0 ≤ K := by grind
  have yp : 0 < y.v := by grind
  have ds : 530*K*y.v ≤ -y.d := by
    apply cancel hk
    have t := product (show 0 ≤ 40*K by grind) (show 0 ≤ 40*K by grind) large large
    have t1 := mul_le_mul_of_nonneg_right t b.nn
    have t2 := mul_nonneg (sq_nonneg (a:=K)) b.nn
    have t3 := b.cube
    grind
  have d2 : 1060*K*(-y.d) ≤ y.dd := by
    apply cancel yp
    have t1 := mul_le_mul_of_nonneg_right ds b.dec
    have t2 := b.moment
    grind
  have quad : 0 ≤ y.dd+502*K*y.d-64000*K^2*y.v := by
    have t1 := mul_le_mul_of_nonneg_left ds kn
    have t2 := mul_nonneg (sq_nonneg (a:=K)) b.nn
    grind
  exact le_trans (mul_nonneg e.nn quad) (armCross kn hl hlk e b.toTail)

theorem lengthBound (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (ratio : S.d = l*S.v)
    (stat : (mean r P S V W x y).d = 0)
    (nonup : (mean r P S V W x y).dd ≤ 0) :
    y.v < 40*K ∧ 1 ≤ 1000000000000*c*K^3 := by
  have sp : 0 < S.v := by have := p.s0; grind
  have sn : 0 ≤ S.v := by grind
  have hl : 0 ≤ l := by
    apply cancel sp
    have := p.s1
    grind
  have hlk : l ≤ K := by
    apply cancel sp
    have := p.s1u
    have := mul_le_mul_of_nonneg_right p.s0 g.nn
    grind
  have j := junctionBound g p a b stat
  have i := intervalCross p.p1 p.p2 sn p.s2 hl ratio a.toTail
  have neg : 360*cross l (times (junction r V W x) y) ≤ -1 := by
    simp [mean,add] at stat nonup
    unfold cross at *
    have := congrArg (fun t => l*t) stat
    dsimp at this
    grind
  have small : y.v < 40*K := by
    by_cases h : 40*K ≤ y.v
    · have := crossLarge g.pos hl hlk j b h
      grind
    grind
  refine ⟨small,?_⟩
  have h1 := crossLower g.nn hl hlk j b.toTail
  have h2 := product j.nn b.nn j.size (show y.v ≤ 40*K by grind)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (a:=K))
  have h4 := mul_nonneg (mul_nonneg g.len g.nn) (sq_nonneg (a:=K))
  grind

end YLow
