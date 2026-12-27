import CorrectForm
import CorrectFloor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol GreenArm
namespace Cell
variable {K L m k a b u v d x y e q : R} {w : R → R}
variable {h Q S : R}
theorem scaleP (ke : K*e^8=1) (z : a=e^4*x) (r : 3*q=a*(a^2+9*a*(K*a)+54*(K*a)^2)) :
    3*(e^4*q)=x^3*((e^8)^2+9*e^8+54) := by
  have y : e^4*(K*a)=x := by rw [z,show e^4*(K*(e^4*x))=K*e^8*x by grind,ke];grind
  have u : 3*(e^4*q)=(e^4*a)*a^2+9*(e^4*(K*a))*a^2+54*(e^4*(K*a))^2*x := by
    have j := congrArg (fun i => e^4*i) r
    dsimp only at j
    rw [z] at *
    grind
  rw [u,y,z];grind

theorem scaleQ (ke : K*e^8=1) (z : a=e^4*x)
    (r : 15*q=a^2*(2*a^3+30*a^2*(K*a)+315*a*(K*a)^2+1701*(K*a)^3)) :
    15*(e^4*q)=x^5*(2*(e^8)^3+30*(e^8)^2+315*e^8+1701) := by
  have y : e^4*(K*a)=x := by rw [z,show e^4*(K*(e^4*x))=K*e^8*x by grind,ke];grind
  have u : 15*(e^4*q)=2*e^4*a^5+30*(e^4*(K*a))*a^4+
      315*(e^4*(K*a))^2*x*a^2+1701*(e^4*(K*a))^3*x^2 := by
    have j := congrArg (fun i => e^4*i) r
    dsimp only at j
    rw [z] at *
    grind
  rw [u,y,z];grind

theorem scaled {s : Segment (layer a L K) L K} (p : Solver s) (cut : L=4*a)
    (ep : 0<e) (ke : K*e^8=1) (z : a=e^4*x)
    (u : q=p.model.energy 0*p.model.mass⁻¹) :
    e^4*p.model.mass=(e^8+3)*x ∧
    3*(e^8+3)*Raw.moment p=x^2*((e^8)^2+9*e^8+54) ∧
    15*(e^8+3)*q=x^4*(2*(e^8)^3+30*(e^8)^2+315*e^8+1701) := by
  obtain ⟨m,r,t⟩ := shortForm p cut
  have i := scaleP ke z r
  have j := scaleQ ke z t
  have o : e^4*p.model.mass=(e^8+3)*x := by
    rw [m,z,show e^4*(e^4*x+3*(K*(e^4*x)))=(e^8+3*(K*e^8))*x by grind,ke];grind
  have xp : 0<x := by
    have := s.len
    have e2 := mul_pos ep ep
    apply (mul_lt_mul_iff_of_pos_left (mul_pos e2 e2)).mp
    grind
  have l := mp p
  have p0 : Raw.moment p*p.model.mass=p.model.loss 0 := by
    unfold Raw.moment;rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have q0 : q*p.model.mass=p.model.energy 0 := by
    rw [u,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  rw [←p0,show e^4*(Raw.moment p*p.model.mass)=(e^4*p.model.mass)*Raw.moment p by grind,o] at i
  rw [←q0,show e^4*(q*p.model.mass)=(e^4*p.model.mass)*q by grind,o] at j
  exact ⟨o,le_antisymm (YLow.cancel xp (by grind)) (YLow.cancel xp (by grind)),
    le_antisymm (YLow.cancel xp (by grind)) (YLow.cancel xp (by grind))⟩
#print axioms scaled
end Cell
end Correct
