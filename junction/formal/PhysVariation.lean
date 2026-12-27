import PhysFund
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

namespace Fund
variable (p : Fund w L r) (x : Test R)

noncomputable def alpha :=
  J w p.C x L-(p.cp L*J w p.S x L)*(p.sp L)⁻¹
noncomputable def U := J w p.S x
noncomputable def V (t : R) := p.alpha x-J w p.C x t
noncomputable def Y (t : R) := p.C.val t*p.U x t+p.S.val t*p.V x t
noncomputable def Z (t : R) := p.cp t*p.U x t+p.sp t*p.V x t
noncomputable def DZ (t : R) :=
  (p.cpp t*p.U x t+p.cp t*mult w p.S x t)+
  (p.spp t*p.V x t+p.sp t*(-mult w p.C x t))

theorem yz (hc : CompleteUnit R) (rw : Regular w) : p.Y x 0=0 := by
  unfold Y U
  rw [p.sz,jzero hc rw]; grind

theorem endZ : p.Z x L=0 := by
  have e : p.sp L ≠ 0 := by have := p.last; grind
  have t := Field.inv_mul_cancel (a:=p.sp L) e
  unfold Z U V alpha
  grind

theorem du (hc : CompleteUnit R) (rw : Regular w) :
    D (p.U x) (mult w p.S x) := jd hc rw p.S x
theorem dv (hc : CompleteUnit R) (rw : Regular w) :
    D (p.V x) (fun t => -(mult w p.C x t)) := by
  apply ((D.const (p.alpha x)).sub (jd hc rw p.C x)).eq
  intro t _
  grind

theorem dy (hc : CompleteUnit R) (rw : Regular w) :
    D (p.Y x) (p.Z x) := by
  apply ((p.dc.mul (p.du x hc rw)).add (p.ds.mul (p.dv x hc rw))).eq
  intro t _
  unfold mult Z
  grind

theorem dz (hc : CompleteUnit R) (rw : Regular w) :
    D (p.Z x) (p.DZ x) :=
  (p.ddc.mul (p.du x hc rw)).add (p.dds.mul (p.dv x hc rw))

theorem eqn (hc : CompleteUnit R) (t : R) (ht : Inside L t) :
    p.DZ x t = r*w t*p.Y x t-w t*x.val t := by
  have l := congrArg (fun z => z*w t*x.val t) (p.wronskian hc t ht)
  unfold DZ Y mult
  rw [p.osc t ht,p.oss t ht]
  grind

#print axioms eqn
end Fund
end Short.Phys
