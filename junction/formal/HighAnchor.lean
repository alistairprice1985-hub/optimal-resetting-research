import High
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

def fullC (u v : Block R) := YLow.add (times v.C u.C) (times v.S u.E)
def fullS (u v : Block R) := YLow.add (times v.C u.S) (times v.S u.D)
def via (u v : Block R) := times u.C v.S
def both (u v : Block R) := times u.S v.S

structure PathBounds (r t : R) (u v : Block R) : Prop where
  cl : AtLeast r t (fullC u v)
  sl : AtLeast r t (fullS u v)
  vl : AtLeast r t (via u v)
  wl : AtLeast r t (both u v)
  cu : AtMost r (t+2) (fullC u v)
  su : AtMost r (t+1) (fullS u v)
  vu : AtMost r (t+1) (via u v)
  wu : AtMost r t (both u v)

variable {u v : Block R}

theorem path (hr : 0 ≤ r) (hu : Valid r a u) (hv : Valid r b v) :
    PathBounds r (a+b) u v := by
  have l := hu.bounds hr
  have k := hv.bounds hr
  exact ⟨((k.clo.mul l.clo).add (k.slo.mul l.elo)).relax (by grind),
    ((k.clo.mul l.slo).add (k.slo.mul l.dlo)).relax (by grind),
    l.clo.mul k.slo,l.slo.mul k.slo,
    ((k.chi.mul l.chi).relax (by grind)).add ((k.shi.mul l.ehi).relax (by grind)),
    ((k.chi.mul l.shi).relax (by grind)).add ((k.shi.mul l.dhi).relax (by grind)),
    (l.chi.mul k.shi).relax (by grind),l.shi.mul k.shi⟩

/-- If C=1+rP and r C'≥t C then r P'≥(t-1)P for t≥0. -/
theorem offset {P C : Jet R} (p : 0 < P.v) (hr : 0 < r)
    (ht : 0 ≤ t) (l : AtLeast r t C)
    (v : C.v = 1+r*P.v) (d : C.d = P.v+r*P.d) : AtLeast r (t-1) P := by
  have a := l.2
  rw [v,d] at a
  exact ⟨by grind,(mul_le_mul_iff_of_pos_left hr).mp (by grind)⟩

theorem path_slope {P : Jet R} (p : 0 < P.v) (hr : 0 < r) (ht : 0 ≤ t)
    (h : PathBounds r t u v)
    (val : (fullC u v).v = 1+r*P.v) (der : (fullC u v).d = P.v+r*P.d)
    (l : AtLeast r (-1) x) (k : AtLeast r (-1) y) :
    AtLeast r (t-1) (mean r P (fullS u v) (via u v) (both u v) x y) := by
  have z : AtLeast r 1 (rate r) := by simp [AtLeast,rate]; grind
  have j := h.wl.mul (z.mul l)
  have a : AtLeast r t (junction r (via u v) (both u v) x) :=
    h.vl.add (j.relax (by grind))
  exact ((offset p hr ht h.cl val der).add ((h.sl.mul l).relax (by grind))).add
    ((a.mul k).relax (by grind))

theorem armSlope (hr : 0 < r) (sp : Spectral r x) : AtLeast r (-1) x := by
  obtain ⟨v,e⟩ := spectralBounds hr sp
  exact ⟨v.nn,by grind⟩

/-- Pointwise data at the rate r. F is the sum of log slopes of the
    two individual Dirichlet solutions. -/
structure Transfer (r F : R) (M : Jet R) : Prop where
  mkData : ∃ a b : R, ∃ u v : Block R, ∃ P x y : Jet R,
    Valid r a u ∧ Valid r b v ∧ F=a+b ∧ 0 < P.v ∧
    (fullC u v).v = 1+r*P.v ∧ (fullC u v).d = P.v+r*P.d ∧
    Spectral r x ∧ Spectral r y ∧
    M = mean r P (fullS u v) (via u v) (both u v) x y

theorem anchor {M : Jet R} {F : R} (hr : 0 < r) (h : Transfer r F M)
    (t : 3 ≤ 2*F) : 0 < M.v ∧ M.v ≤ 2*r*M.d ∧ 0 < M.d := by
  obtain ⟨a,b,u,v,P,x,y,l,k,rfl,p,val,der,sx,sy,rfl⟩ := h.mkData
  have z := path (show 0 ≤ r by grind) l k
  have X := armSlope hr sx
  have Y := armSlope hr sy
  have s := path_slope p hr (show 0 ≤ a+b by grind) z val der X Y
  have m0 := mul_nonneg z.sl.1 X.1
  have w0 := mul_nonneg z.wl.1 (mul_nonneg (show 0 ≤ r by grind) X.1)
  have u0 := z.vl.1
  have v0 := mul_nonneg (show 0 ≤ (via u v).v + (both u v).v*(r*x.v) by grind) Y.1
  let M := mean r P (fullS u v) (via u v) (both u v) x y
  have pos : 0 < M.v := by
    unfold M; simp only [mean,interval,junction,times,rate,YLow.add]; grind
  have sv : (a+b-1)*M.v ≤ r*M.d := s.2
  have j := mul_le_mul_of_nonneg_right t (show 0 ≤ M.v by grind)
  have inc : M.v ≤ 2*r*M.d := by grind
  have dm : 0 < M.d := (mul_lt_mul_iff_of_pos_left hr).mp (by grind)
  exact ⟨pos,inc,dm⟩
#print axioms anchor

end High
