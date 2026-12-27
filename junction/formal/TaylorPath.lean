import Taylor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {b c : R} {u v Cs Ss Ct St Ds P : Nat → R}
variable {A B : R → Jet R}

def mul (A B : R → Jet R) (r : R) := YLow.times (A r) (B r)
def plus (A B : R → Jet R) (r : R) := YLow.add (A r) (B r)

theorem addFactors (a : PathFactor A) (e : PathFactor B) : PathFactor (plus A B) := by
  refine ⟨a.toCurve.add e.toCurve,?_,?_⟩
  · have := a.atZero
    have := e.atZero
    simp only [plus,YLow.add]; grind
  intro r hr
  obtain ⟨_,_,_⟩ := a.signs r hr
  obtain ⟨_,_,_⟩ := e.signs r hr
  simp only [plus,YLow.add]; grind

theorem productSlope {v d w e : R} (l : b+c=1) (x : 0 ≤ v) (y : 0 ≤ w)
    (p : b^2*v ≤ 6*d) (q : c^2*w ≤ 6*e) : v*w ≤ 12*(d*w+v*e) := by
  have sq := sq_nonneg (a:=b-c)
  have h : 1 ≤ 2*(b^2+c^2) := by
    rw [show c=1-b by grind] at sq ⊢
    grind
  have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg x y)
  have h2 := mul_le_mul_of_nonneg_right p y
  have h3 := mul_le_mul_of_nonneg_left q x
  grind

theorem multiply (l : b+c=1) (a : Realizes u A) (e : Realizes v B)
    (s : b^2*u 0 ≤ 6*u 1) (t : c^2*v 0 ≤ 6*v 1) : PathFactor (mul A B) := by
  refine ⟨a.curve.mul e.curve,?_,?_⟩
  · simp only [mul,times]
    apply productSlope l (a.signs 0 (le_refl _)).2.1 (e.signs 0 (le_refl _)).2.1
    · rw [a.at0.1,a.at0.2]; exact s
    · rw [e.at0.1,e.at0.2]; exact t
  intro r hr
  obtain ⟨_,x,y,z⟩ := a.signs r hr
  obtain ⟨_,i,j,k⟩ := e.signs r hr
  have := mul_nonneg x i
  have := mul_nonneg x j
  have := mul_nonneg y i
  have := mul_nonneg y j
  have := mul_nonneg z i
  have := mul_nonneg x k
  simp only [mul,times]; grind

/-- The units are b+c=1. The lower bound b²/6 also suffices for the
cosine entries C and D, whose usual lower bound is b²/2. -/
structure Leg (b v : R) (a : Nat → R) : Prop extends Entire a where
  base : a 0=v
  slope : b^2*a 0 ≤ 6*a 1

def through (Sb Db Cc Sc : R → Jet R) :=
  plus (mul Sb Cc) (mul Db Sc)

structure Pieces (b c : R) (Cb Sb Db Cc Sc : Nat → R) : Prop where
  length : b+c=1
  first : 0 ≤ b
  last : 0 < c
  cb : Leg b 1 Cb
  sb : Leg b b Sb
  db : Leg b 1 Db
  cc : Leg c 1 Cc
  sc : Leg c c Sc

structure Factors (S V W : R → Jet R) : Prop where
  s : PathFactor S
  v : PathFactor V
  w : PathFactor W
  spos : ∀ r, 0 ≤ r → 0 < (S r).v
  vpos : ∀ r, 0 ≤ r → 0 < (V r).v

theorem pathProducts (hc : CompleteUnit R) (p : Pieces b c Cs Ss Ds Ct St) :
    ∃ Cb Sb Db Cc Sc,
    Realizes Cs Cb ∧ Realizes Ss Sb ∧ Realizes Ds Db ∧ Realizes Ct Cc ∧ Realizes St Sc ∧
    Factors (through Sb Db Cc Sc) (mul Cb Sc) (mul Sb Sc) := by
  obtain ⟨Cb,cb⟩ := p.cb.toEntire.realize hc
  obtain ⟨Sb,sb⟩ := p.sb.toEntire.realize hc
  obtain ⟨Db,db⟩ := p.db.toEntire.realize hc
  obtain ⟨Cc,cc⟩ := p.cc.toEntire.realize hc
  obtain ⟨Sc,sc⟩ := p.sc.toEntire.realize hc
  have t1 := multiply p.length sb cc p.sb.slope p.cc.slope
  have t2 := multiply p.length db sc p.db.slope p.sc.slope
  have t3 := multiply p.length cb sc p.cb.slope p.sc.slope
  have t4 := multiply p.length sb sc p.sb.slope p.sc.slope
  have lo (r : R) (hr : 0 ≤ r) : 0 < (Sc r).v :=
    lt_of_lt_of_le p.last (by rw [←p.sc.base]; exact (sc.signs r hr).1)
  refine ⟨Cb,Sb,Db,Cc,Sc,cb,sb,db,cc,sc,addFactors t1 t2,t3,t4,?_,?_⟩
  · intro r hr
    have xp : 0 < (Db r).v :=
      lt_of_lt_of_le zero_lt_one (by rw [←p.db.base]; exact (db.signs r hr).1)
    have a := mul_pos xp (lo r hr)
    have y := mul_nonneg (sb.signs r hr).2.1 (cc.signs r hr).2.1
    simp only [through,plus,mul,times,YLow.add]; grind
  intro r hr
  have xp : 0 < (Cb r).v :=
    lt_of_lt_of_le zero_lt_one (by rw [←p.cb.base]; exact (cb.signs r hr).1)
  exact mul_pos xp (lo r hr)

#print axioms pathProducts
end Short.Taylor
