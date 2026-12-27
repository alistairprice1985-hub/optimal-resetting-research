import ClearCos
import RegLeaf
import ArborOrient
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {h z X K : R} {E : R → R}

/-- With constant density h² the reflecting flux at rate z² is hz tanh(hzX). -/
theorem loadRho (e : Switch.BM.Exponential E) {s : Segment (fun _ => h^2) X K}
    (d : Solver s) (hp : 0<h) (zp : 0<z) :
    z*d.model.rho (z^2)*C E (h*z) X = h*S E (h*z) X := by
  obtain ⟨u,a,j,k,l⟩:=d.traces (sq_nonneg (a:=z))
  have m:=Arbor.homogeneousEdge a
  have n : Arbor.Hom X ((h*z)^2) (fun _=>1) (d.f (z^2)).val u := by
    refine ⟨m.value,?_⟩
    rw [show (fun x => (h*z)^2*(1:R)*(d.f (z^2)).val x)=
        (fun x => z^2*h^2*(d.f (z^2)).val x) by funext x;grind]
    exact m.deriv
  have q:=(evaluate s.complete e (mul_pos hp zp) (le_of_lt s.len) n).2
  rw [k,j] at q
  have :=congrArg (fun t => t*C E (h*z) X) l
  exact le_antisymm ((mul_le_mul_iff_of_pos_left zp).mp (by grind))
    ((mul_le_mul_iff_of_pos_left zp).mp (by grind))
#print axioms loadRho
end Clear
