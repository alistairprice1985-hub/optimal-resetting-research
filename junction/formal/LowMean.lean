import LowBase
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

structure Regime (K r c : R) : Prop where
  contrast : 1 ≤ K
  rate : 0 ≤ r
  low : r*K ≤ 1
  len : 0 ≤ c
  unit : c ≤ 1

theorem Regime.pos (g : Regime K r c) : 0 < K := by
  have := g.contrast
  grind

theorem Regime.nn (g : Regime K r c) : 0 ≤ K := by
  have := g.contrast
  grind

/-- Expanding the stationarity equation and dropping the last two dissipative terms. -/
theorem stationaryEstimate (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    -x.d+c*(-y.d) ≤ K^2+K*x.v+4*c*K*y.v+8*c*x.v*y.v := by
  have sw : -x.d ≤ S.v*(-x.d) := by
    have := mul_le_mul_of_nonneg_right p.s0 a.dec
    grind
  have vw := mul_le_mul_of_nonneg_right p.v0 b.dec
  have rw0 := mul_nonneg g.rate p.w0
  have t1 := mul_nonneg rw0 (mul_nonneg a.dec b.nn)
  have t2 := mul_nonneg rw0 (mul_nonneg a.nn b.dec)
  have t3 := mul_le_mul_of_nonneg_right p.s1u a.nn
  have t4 := mul_le_mul_of_nonneg_right p.v1u b.nn
  have xy := mul_nonneg a.nn b.nn
  have t5 := mul_le_mul_of_nonneg_right p.w0u xy
  have wr : r*W.d ≤ 4*c := by
    have := mul_le_mul_of_nonneg_left p.w1u g.rate
    have := mul_le_mul_of_nonneg_right g.low g.len
    grind
  have t6 := mul_le_mul_of_nonneg_right wr xy
  have t7 := p.p1u
  simp [mean,interval,junction,add,times,rate] at stat
  grind

theorem cubicBound (hk : 0 < K) (hu : 0 ≤ u)
    (h : u^3 ≤ 3*K*(K^2+5*K*u+8*u^2)) : u < 30*K := by
  by_cases hh : 30*K ≤ u
  · have hk' : 0 ≤ K := by grind
    have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg (a:=K))
    have h2 := mul_le_mul_of_nonneg_right hh (mul_nonneg hk' hu)
    have h3 := mul_le_mul_of_nonneg_right hh (sq_nonneg (a:=u))
    have h4 := mul_pos hk (mul_pos hk hk)
    grind
  grind

theorem massBounds (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    x.v < 30*K ∧ c*y.v < 30*K ∧ -x.d < 8000*K^2 ∧
      x.v^3 < (30*K)^3 ∧ c*y.v^3 < (30*K)^3 := by
  have cc := mul_nonneg g.len b.nn
  obtain ⟨m,hx,hy,hm⟩ : ∃ m, x.v ≤ m ∧ c*y.v ≤ m ∧ m^3 ≤ 3*K*(-x.d+c*(-y.d)) := by
    have d1 := mul_nonneg g.nn a.dec
    have d2 := mul_nonneg g.nn (mul_nonneg g.len b.dec)
    cases (show x.v ≤ c*y.v ∨ c*y.v ≤ x.v from le_total) with
    | inl hs =>
      refine ⟨c*y.v,hs,le_refl _,?_⟩
      have hc : c^3 ≤ c := by
        have t := product g.len g.len g.unit g.unit
        have t' := mul_le_mul_of_nonneg_right t g.len
        grind
      have t := mul_le_mul_of_nonneg_right hc (mul_nonneg b.nn (mul_nonneg b.nn b.nn))
      have t' := mul_le_mul_of_nonneg_left b.cube g.len
      grind
    | inr hs =>
      refine ⟨x.v,le_refl _,hs,?_⟩
      have := a.cube
      grind
  have mn := le_trans a.nn hx
  have ds : -x.d+c*(-y.d) ≤ K^2+5*K*m+8*m^2 := by
    have h1 := stationaryEstimate g p a b stat
    have h2 := mul_le_mul_of_nonneg_left hx g.nn
    have h3 := mul_le_mul_of_nonneg_left hy g.nn
    have h4 := product a.nn cc hx hy
    grind
  have mb := cubicBound g.pos mn (le_trans hm (mul_le_mul_of_nonneg_left ds
      (show 0 ≤ 3*K by have := g.nn; grind)))
  have ud : -x.d+c*(-y.d) < 8000*K^2 := by
    have h1 := mul_le_mul_of_nonneg_left (show m ≤ 30*K by grind) g.nn
    have h2 := mul_le_mul_of_nonneg_left (show m ≤ 30*K by grind) mn
    have h3 := mul_pos g.pos g.pos
    grind
  have h2 := mul_lt_mul_of_pos_left ud g.pos
  have h3 := mul_nonneg g.len b.dec
  have h4 := mul_nonneg g.nn h3
  have h5 := mul_nonneg g.nn a.dec
  have h6 := a.cube
  have h7 := mul_le_mul_of_nonneg_left b.cube g.len
  have h8 := mul_pos g.pos (mul_pos g.pos g.pos)
  grind

theorem meanBound (g : Regime K r c) (p : Path K c P S V W)
    (a : Arm K r x) (b : Arm K r y)
    (stat : (mean r P S V W x y).d = 0) :
    (mean r P S V W x y).v ≤ 4000*K := by
  obtain ⟨hx,hy,_⟩ := massBounds g p a b stat
  have h1 := mul_le_mul_of_nonneg_right p.s0u a.nn
  have h2 := mul_le_mul_of_nonneg_right p.v0u b.nn
  have h3 : r*x.v ≤ 30 := by
    have := mul_le_mul_of_nonneg_left (show x.v ≤ 30*K by grind) g.rate
    have := g.low
    grind
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg p.w0 b.nn)
  have h5 := mul_le_mul_of_nonneg_right p.w0u b.nn
  have h6 := p.p0
  have h7 := g.nn
  simp [mean,interval,junction,add,times,rate]
  grind

end YLow
