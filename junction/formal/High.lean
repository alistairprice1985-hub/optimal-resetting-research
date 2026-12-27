import Count
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

/-- Logarithmic derivative inequalities, without dividing by a
    possibly vanishing transfer entry. -/
def AtLeast (r a : R) (x : Jet R) := 0 ≤ x.v ∧ a*x.v ≤ r*x.d
def AtMost (r a : R) (x : Jet R) := 0 ≤ x.v ∧ r*x.d ≤ a*x.v

theorem AtLeast.add (f : AtLeast r a x) (g : AtLeast r a y) :
    AtLeast r a (YLow.add x y) := by
  unfold AtLeast at *
  simp only [YLow.add]; grind

theorem AtMost.add (f : AtMost r a x) (g : AtMost r a y) :
    AtMost r a (YLow.add x y) := by
  unfold AtMost at *
  simp only [YLow.add]; grind

theorem AtMost.relax (f : AtMost r a x) (l : a ≤ b) : AtMost r b x :=
  ⟨f.1,le_trans f.2 (mul_le_mul_of_nonneg_right l f.1)⟩

theorem AtLeast.relax (f : AtLeast r a x) (l : b ≤ a) : AtLeast r b x :=
  ⟨f.1,le_trans (mul_le_mul_of_nonneg_right l f.1) f.2⟩

theorem AtLeast.mul (f : AtLeast r a x) (g : AtLeast r b y) :
    AtLeast r (a+b) (times x y) := by
  have := mul_le_mul_of_nonneg_right f.2 g.1
  have := mul_le_mul_of_nonneg_left g.2 f.1
  refine ⟨mul_nonneg f.1 g.1,?_⟩
  simp only [times]; grind

theorem AtMost.mul (f : AtMost r a x) (g : AtMost r b y) :
    AtMost r (a+b) (times x y) := by
  have := mul_le_mul_of_nonneg_right f.2 g.1
  have := mul_le_mul_of_nonneg_left g.2 f.1
  refine ⟨mul_nonneg f.1 g.1,?_⟩
  simp only [times]; grind

/-- x/y is a Dirichlet energy. Terms k and p are the kinetic
    and density integrals of the minimizing extension. -/
def Energy (r : R) (x y : Jet R) :=
  ∃ k p : R, 0 ≤ k ∧ 0 ≤ p ∧ x.v = (k+r*p)*y.v ∧
    x.d = p*y.v + (k+r*p)*y.d

theorem Energy.lower (e : Energy r x y) (hr : 0 ≤ r)
    (l : AtLeast r a y) : AtLeast r a x := by
  obtain ⟨k,p,hk,hp,v,d⟩ := e
  have rp := mul_nonneg hr hp
  have m : 0 ≤ k+r*p := by grind
  have := mul_le_mul_of_nonneg_left l.2 m
  have := mul_nonneg rp l.1
  rw [AtLeast,v,d]
  exact ⟨mul_nonneg m l.1,by grind⟩

theorem Energy.upper (e : Energy r x y) (hr : 0 ≤ r)
    (u : AtMost r a y) : AtMost r (a+1) x := by
  obtain ⟨k,p,hk,hp,v,d⟩ := e
  have rp := mul_nonneg hr hp
  have m : 0 ≤ k+r*p := by grind
  have := mul_le_mul_of_nonneg_left u.2 m
  have := mul_nonneg hk u.1
  rw [AtMost,v,d]
  exact ⟨mul_nonneg m u.1,by grind⟩

/-- Supporting lines from the energy variational principle suffice.
    The derivative at contact is proved with Fermat's lemma. -/
theorem energyTouch {f g df dg : R → R} (hr : 0 < r)
    (h : Moments.Der f df) (u : Moments.Der g dg)
    (vf : f r = x.v) (vg : g r = y.v) (dx : df r = x.d) (dy : dg r = y.d)
    (hk : 0 ≤ a) (hp : 0 ≤ b) (touch : f r = (a+r*b)*g r)
    (majorant : ∀ t, 0 < t → f t ≤ (a+t*b)*g t) : Energy r x y := by
  have d := ((((Moments.Der.const a).add
    (Moments.Der.id.mul (Moments.Der.const b))).mul u).sub h)
  obtain ⟨t,ht,tr,_⟩ := smaller hr hr
  have z := d.interior ht tr (show r < r+r by grind) (by
    intro y hy _
    have := majorant y (by grind)
    grind)
  rw [vg,dx,dy] at z
  exact ⟨a,b,hk,hp,by grind,by grind⟩

structure Block (R : Type) where
  C : Jet R
  S : Jet R
  E : Jet R
  D : Jet R

/-- λ is r S'/S. The first two energies have endpoint values 1,0
    and 0,1. The last uses the reflecting left endpoint. -/
structure Piece (r a : R) (m : Block R) : Prop where
  pos : 0 < m.S.v
  nonneg : 0 ≤ a
  slope : r*m.S.d = a*m.S.v
  left : Energy r m.C m.S
  right : Energy r m.D m.S
  reflect : Energy r m.E m.C

structure Bounds (r a : R) (m : Block R) : Prop where
  slo : AtLeast r a m.S
  shi : AtMost r a m.S
  clo : AtLeast r a m.C
  chi : AtMost r (a+1) m.C
  dlo : AtLeast r a m.D
  dhi : AtMost r (a+1) m.D
  elo : AtLeast r a m.E
  ehi : AtMost r (a+2) m.E

theorem Piece.bounds {m : Block R} (e : Piece r a m) (hr : 0 ≤ r) : Bounds r a m := by
  have p := e.pos
  have q := e.slope
  have l : AtLeast r a m.S := ⟨by grind,by grind⟩
  have u : AtMost r a m.S := ⟨by grind,by grind⟩
  have cl := e.left.lower hr l
  have cu := e.left.upper hr u
  have dl := e.right.lower hr l
  have du := e.right.upper hr u
  have eu := (e.reflect.upper hr cu).relax (show a+1+1 ≤ a+2 by grind)
  exact ⟨l,u,cl,cu,dl,du,e.reflect.lower hr cl,eu⟩

def zeroJ (R : Type) [Field R] : Jet R := ⟨0,0,0⟩
def oneJ (R : Type) [Field R] : Jet R := ⟨1,0,0⟩

def empty (R : Type) [Field R] : Block R := ⟨oneJ R,zeroJ R,zeroJ R,oneJ R⟩

theorem emptyBounds (r : R) : Bounds r 0 (empty R) := by
  constructor <;> simp only [empty,zeroJ,oneJ,AtLeast,AtMost] <;> grind

def Valid (r a : R) (m : Block R) := Piece r a m ∨ (a = 0 ∧ m = empty R)

theorem Valid.bounds {m : Block R} (h : Valid r a m) (hr : 0 ≤ r) : Bounds r a m := by
  rcases h with e|⟨rfl,rfl⟩
  · exact e.bounds hr
  exact emptyBounds _

#print axioms Piece.bounds

end High
