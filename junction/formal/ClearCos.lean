import ArborSolution
import OpticExponential
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


def C (E : R → R) (z x : R) := (2:R)⁻¹*(E (z*x)+E (-(z*x)))
def S (E : R → R) (z x : R) := (2:R)⁻¹*(E (z*x)-E (-(z*x)))

theorem twiceC (E : R → R) (z x : R) : 2*C E z x=E (z*x)+E (-(z*x)) := by
  unfold C
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]

theorem twiceS (E : R → R) (z x : R) : 2*S E z x=E (z*x)-E (-(z*x)) := by
  unfold S
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]

theorem evenC (E : R → R) (z x : R) : C E z (-x)=C E z x := by
  unfold C; rw [show z*(-x)= -(z*x) by grind,show - -(z*x)=z*x by grind]; grind

theorem sym (e : Switch.BM.Exponential E) (z x y : R) :
    C E z (x+y)=C E z x*C E z y+S E z x*S E z y ∧
    S E z (x+y)=S E z x*C E z y+C E z x*S E z y := by
  unfold C S
  rw [show z*(x+y)=z*x+z*y by grind,show -(z*x+z*y)= -(z*x)+ -(z*y) by grind,e.add,e.add]
  have := Field.mul_inv_cancel (a:=(2:R)) (by grind)
  grind

theorem doubleC (e : Switch.BM.Exponential E) (z x y : R) :
    2*C E z x*C E z y=C E z (x+y)+C E z (x-y) ∧
    2*S E z x*S E z y=C E z (x+y)-C E z (x-y) := by
  have l := (sym e z x y).1
  have r := (sym e z x (-y)).1
  have v : S E z (-y)= -S E z y := by
    unfold S; rw [show z*(-y)= -(z*y) by grind,show - -(z*y)=z*y by grind]; grind
  rw [evenC,v,show x+ -y=x-y by grind] at r
  grind

theorem exponential (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (hz : 0<z) (L : R) :
    Arbor.Hom L (z^2) (fun _ => 1) (fun t => E (z*t)) (fun t => z*E (z*t)) := by
  letI : Bridge.Euclidean R := Classical.choice (Bridge.metric hc)
  have h := Optical.expInt hc e ((Pr.ident (L:=L) hc).scale hc z) (by intro x l; grind)
  rw [show (fun t => E (z*t)*(z*1))=(fun t => z*E (z*t)) by funext t; grind] at h
  refine ⟨h,?_⟩
  have d := h.scale hc z
  rw [show (fun t => z*(z*E (z*t)))=(fun t => z^2*1*E (z*t)) by funext t; grind] at d
  exact d

theorem evaluate (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (hz : 0<z) (hl : 0≤L) (u : Arbor.Hom L (z^2) (fun _ => 1) F f) :
    z*F L=z*F 0*C E z L+f 0*S E z L ∧
    f L=z*F 0*S E z L+f 0*C E z L := by
  have g := exponential hc e hz L
  have v : Arbor.Hom L (z^2) (fun _ => 1) (fun t => E (z*(L-t)))
      (fun t => -(z*E (z*(L-t)))) := by
    refine ⟨Arbor.primitiveRev g.value hc,?_⟩
    have b := (Arbor.primitiveRev g.deriv hc).scale hc (-1)
    unfold Arbor.rev at b
    rw [show (fun x => -1*(z*E (z*(L-x))))=(fun t => -(z*E (z*(L-t)))) by funext;grind,
      show (fun x => -1* -(z^2*1*E (z*(L-x))))=(fun x => z^2*1*E (z*(L-x))) by funext; grind] at b
    exact b
  have i := u.wronskian g hc hl
  have j := u.wronskian v hc hl
  rw [Semiring.mul_zero,e.zero] at i
  rw [show L-L=0 by grind,Semiring.mul_zero,e.zero,show L-0=L by grind] at j
  have d := congrArg (· * E (-(z*L))) i
  have := e.inverse (z*L)
  have := twiceC E z L
  have := twiceS E z L
  grind
end Clear

