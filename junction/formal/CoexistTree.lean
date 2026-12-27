import CoexistSeries
import CoexistMoments
import CoexistBend
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {z : Params R} {y r : R}

structure Model (z : Params R) where
  P : Series R
  S : Series R
  W : Series R
  U : Series R
  V : Series R
  pg : P.Good z.Y
  sg : S.Good z.Y
  wg : W.Good z.Y
  ug : U.Good z.Y
  vg : V.Good z.Y
  h : R
  q : R → R
  v : R → R
  short : ShortData z h
  long : ∀ y, Inside z.Y y → LongData z y (q y) (v y)
  path : ∀ y, Inside z.Y y → ∀ r, 0 ≤ r →
    1/2+r*(1/24) ≤ P.atR y r ∧ 1+r*(1/6) ≤ S.atR y r ∧ 1+r*(1/12) ≤ W.atR y r
  su : ∀ y, Inside z.Y y → ∀ r, 0 ≤ r → Stieltjes z.m z.p r (U.atR y r)
  sv : ∀ y, Inside z.Y y → ∀ r, 0 ≤ r → Stieltjes z.n (q y) r (V.atR y r)
  p0 : ∀ y, Inside z.Y y → P.v y = 1/2 ∧ P.d y = 1/24 ∧ P.sec y 0 = 1/720
  s0 : ∀ y, Inside z.Y y → S.v y = 1 ∧ S.d y = 1/6 ∧ S.sec y 0 = 1/120
  w0 : ∀ y, Inside z.Y y → W.v y = 1 ∧ W.d y = 1/12
  u0 : ∀ y, Inside z.Y y → U.v y = z.m ∧ U.d y = -z.m*z.p ∧ U.sec y 0 = z.m*h
  v0 : ∀ y, Inside z.Y y → V.v y = z.n ∧ V.d y = -z.n*q y ∧ V.sec y 0 = z.n*v y

namespace Model
open Series
variable (d : Model z)
def big : Series R := d.P.add (d.S.mul d.U)
def small : Series R := (Series.const (1/2:R)).mul
  (d.S.add ((((Series.const (1/2:R)).mul Series.rate).mul d.W).mul d.U))
def total : Series R := d.big.add (d.small.mul d.V)

theorem regular : d.total.Good z.Y :=
  (d.pg.add (d.sg.mul d.ug)).add (((Good.const _).mul
    (d.sg.add ((((Good.const _).mul Good.rate).mul d.wg).mul d.ug))).mul d.vg)

theorem equation (y r : R) :
    d.total.atR y r = mean (d.P.atR y r) (d.S.atR y r) (d.W.atR y r) (d.U.atR y r) (d.V.atR y r) r := by
  simp only [total,big,small,at_add,at_mul,at_const,at_rate,mean]

theorem bigJet (i : Inside z.Y y) :
    d.big.v y = 1/2+z.m ∧ d.big.d y = a1 z ∧ d.big.sec y 0 = a2 z d.h := by
  obtain ⟨a,b,c⟩ := d.p0 y i
  obtain ⟨f,g,h⟩ := d.s0 y i
  obtain ⟨j,k,l⟩ := d.u0 y i
  simp only [big,a1,a2,Series.add,Series.mul,at_zero,a,b,c,f,g,h,j,k,l]
  grind

theorem smallJet (i : Inside z.Y y) :
    d.small.v y = 1/2 ∧ d.small.d y = 1/2*beta z ∧ d.small.sec y 0 = 1/2*delta z := by
  obtain ⟨a,b⟩ := d.w0 y i
  obtain ⟨f,g,h⟩ := d.s0 y i
  obtain ⟨j,k,l⟩ := d.u0 y i
  simp only [small,beta,delta,Series.add,Series.mul,Series.const,Series.rate,at_zero,a,b,f,g,h,j,k,l]
  grind

theorem jet (i : Inside z.Y y) : d.total.v y = initial z ∧
    d.total.d y = slope z (d.q y) ∧ d.total.sec y 0 = bend z d.h (d.q y) (d.v y) := by
  obtain ⟨a,b,c⟩ := d.bigJet i
  obtain ⟨f,g,h⟩ := d.smallJet i
  obtain ⟨j,k,l⟩ := d.v0 y i
  simp only [total,Series.add,Series.mul,at_zero,a,b,c,f,g,h,j,k,l,initial,slope,bend,weight]
  grind

theorem qnonnegative (e : Cert z) (i : Inside z.Y y) : 0 ≤ d.q y := by
  have g := ((d.long y i).firstBounds e i).1
  apply le_trans _ g
  rw [Field.div_eq_mul_inv]
  have a := le_of_lt e.dpos
  exact mul_nonneg (mul_nonneg (mul_nonneg a a) i.1) (le_of_lt (inv_pos_iff.mpr e.npos))

def transfer (e : Cert z) (i : Inside z.Y y) (hr : 0 ≤ r) :
    Rate z r (d.total.atR y r) :=
  ⟨d.P.atR y r,d.S.atR y r,d.W.atR y r,d.U.atR y r,d.V.atR y r,
   (d.path y i r hr).1,(d.path y i r hr).2.1,(d.path y i r hr).2.2,d.su y i r hr,
   le_of_lt (stPos (d.sv y i r hr) e.npos hr (d.qnonnegative e i)),d.equation y r⟩

theorem high (e : Cert z) (i : Inside z.Y y) (hr : 24 * initial z < r) :
    d.total.v y ≤ d.total.atR y r := by
  have ip : 0 < initial z := by
    have := e.m
    have := halfPos (R:=R)
    have := mul_pos halfPos e.npos
    unfold initial
    grind
  have rp : 0 ≤ r := by grind
  rw [(d.jet i).1]
  apply le_trans _ ((d.transfer e i rp).high e rp)
  have u := mul_lt_mul_of_pos_right hr (frac (show (0:R)<24 by grind))
  have l : (24:R)*(1/24) = 1 := by
    rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (show (24:R) ≠ 0 by grind)]
  have := congrArg (· * initial z) l
  have := halfPos (R:=R)
  grind
#print axioms jet
end Model
end Coexist
