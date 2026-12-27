import AsymRevTest
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
open Series
variable {y r : R} (d : Model w z)

def big := d.P.add (d.T.mul d.U)
def small := d.S.add ((rate.mul d.W).mul d.U)
def total := (big d).add ((small d).mul d.V)
def initial (w : Point R) (z : Params R) := (1:R)/2+w.c*z.m+z.n

theorem regular : (total d).Good z.Y :=
  (d.pg.add (d.tg.mul d.ug)).add ((d.sg.add ((Good.rate.mul d.wg).mul d.ug)).mul d.vg)

theorem equation (y r : R) :
    (total d).atR y r = mean (d.P.atR y r) (d.S.atR y r) (d.T.atR y r)
      (d.W.atR y r) (d.V.atR y r) (d.U.atR y r) r := by
  simp only [total,big,small,at_add,at_mul,at_rate,mean]
  grind

theorem bigJet (i : Inside z.Y y) :
    (big d).v y = 1/2+w.c*z.m ∧ (big d).d y = first w z ∧ (big d).sec y 0 = second w z d.h := by
  obtain ⟨a,b,c⟩ := d.p0 y i
  obtain ⟨f,g,h⟩ := d.t0 y i
  obtain ⟨j,k,l⟩ := d.u0 y i
  simp only [big,first,second,Series.add,Series.mul,at_zero,a,b,c,f,g,h,j,k,l]
  grind

theorem smallJet (i : Inside z.Y y) :
    (small d).v y = 1 ∧ (small d).d y = beta w z ∧ (small d).sec y 0 = delta w z := by
  obtain ⟨a,b⟩ := d.w0 y i
  obtain ⟨f,g,h⟩ := d.s0 y i
  obtain ⟨j,k,l⟩ := d.u0 y i
  simp only [small,beta,delta,Series.add,Series.mul,Series.rate,at_zero,a,b,f,g,h,j,k,l]
  grind

theorem jet (i : Inside z.Y y) : (total d).v y = initial w z ∧
    (total d).d y = slope w z (d.q y) ∧ (total d).sec y 0 = bend w z d.h (d.q y) (d.v y) := by
  obtain ⟨a,b,c⟩ := bigJet d i
  obtain ⟨f,g,h⟩ := smallJet d i
  obtain ⟨j,k,l⟩ := d.v0 y i
  simp only [total,Series.add,Series.mul,at_zero,a,b,c,f,g,h,j,k,l,initial,slope,bend]
  grind

theorem base (e : Witness w H z) (a : Test w z) (i : Inside z.Y y) (hr : 0 ≤ r)
    (t : w.c+r*(w.c*w.J) ≤ d.T.atR y r) :
    w.c*z.m ≤ d.T.atR y r*d.U.atR y r ∧ 1 ≤ d.S.atR y r ∧ 0 ≤ d.W.atR y r ∧
    0 ≤ d.U.atR y r ∧ 0 ≤ d.V.atR y r := by
  have st := d.su y i r hr
  have l := jensen st hr (le_of_lt (spPos e))
  have hi := stPos st e.m hr (le_of_lt (spPos e))
  have v := stPos (d.sv y i r hr) e.npos hr (d.qnonnegative e i)
  obtain ⟨_,s,_,u⟩ := d.path y i r hr
  have := mul_nonneg hr (le_of_lt w.ha)
  have := mul_nonneg hr (le_of_lt (frac (show (0:R)<6 by grind)))
  refine ⟨?_,by grind,le_trans (mul_nonneg (le_of_lt (mul_pos w.hc w.hb)) (by grind)) u,
    le_of_lt hi,le_of_lt v⟩
  have := mul_le_mul_of_nonneg_left (le_of_lt a.ps) (mul_nonneg hr (le_of_lt w.hc))
  have lt : w.c*(1+r*z.p) ≤ d.T.atR y r := by grind
  have := mul_le_mul_of_nonneg_right lt (le_of_lt hi)
  have := mul_le_mul_of_nonneg_left l (le_of_lt w.hc)
  grind

theorem lower (e : Witness w H z) (a : Test w z) (i : Inside z.Y y) (hr : 0 ≤ r)
    (t : w.c+r*(w.c*w.J) ≤ d.T.atR y r) :
    1/2+r*(1/24)+w.c*z.m ≤ (total d).atR y r := by
  obtain ⟨l,s,wg,u,v⟩ := base d e a i hr t
  have := mul_nonneg (mul_nonneg hr wg) u
  have h := mul_nonneg (show 0 ≤ d.S.atR y r+r*d.W.atR y r*d.U.atR y r by grind) v
  have := (d.path y i r hr).1
  rw [equation,mean]
  grind

#print axioms jet
end Asym.Rev
