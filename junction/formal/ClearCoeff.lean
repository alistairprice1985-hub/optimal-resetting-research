import RegBasis
import ReflectDen
import TowerFactor
import ArborSolution
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


def coeffs (a : R) (n : Nat) := a^(2*n)*(Tower.fac (2*n))⁻¹

theorem primitiveMono (hc : CompleteUnit R) (s : Density L (fun _ => 1))
    (q : Reg L f) (n : Nat) (h : ∀ x, Inside L x → Tower.fac n * f x=x^n)
    (x : R) (hx : Inside L x) :
    Tower.fac (n+1) * I f x=x^(n+1) := by
  have t := (RI.kernel hc s).powers n x hx
  change ((n+1:Nat):R)*I (mono n) x=x^(n+1) at t
  have eq := (q.scale (Tower.fac n)).equalI (ofBV (powersBV L n)) hc hx h
  rw [q.scaleI hc _ hx] at eq
  rw [Tower.fac,Semiring.mul_assoc,eq,t]

theorem formula (hc : CompleteUnit R) (s : Density L (fun _ => 1)) (n : Nat)
    (x : R) (h : Inside L x) :
    Tower.fac (2*n) * iter (RI.kernel hc s).op (mono 0) n x=x^(2*n) := by
  induction n generalizing x with
  | zero => rw [iter,show 2*0=0 by omega,Tower.fac];unfold mono; grind
  | succ n ih =>
    let k := RI.kernel hc s
    let f := iter k.op (mono 0) n
    have r : Reg L f := admissible (op:=k.op) (k.op.poly 0) n
    have l : ∀ t, Inside L t → Tower.fac (2*n+1)*I f t=t^(2*n+1) :=
      primitiveMono hc s r (2*n) ih
    have u : Reg L (I f) := ofBV (r.map hc)
    rw [show 2*(n+1)=2*n+1+1 by omega]
    change Tower.fac _ * I (I (wt (fun _ => 1) f)) x=_
    rw [show wt (fun _ => (1:R)) f=f by funext; unfold wt; grind]
    exact primitiveMono hc s u _ l x h

theorem seriesEq (hc : CompleteUnit R) (s : Density L (fun _ => 1)) (l : 0≤L) :
    coeff (RI.kernel hc s).op (mono 0) L = coeffs L := by
  funext n
  unfold coeff coeffs
  rw [←formula hc s n L (endpoint l)]
  have := Field.mul_inv_cancel (a:=(Tower.fac (2*n):R)) (by have := Tower.pos (R:=R) (2*n); grind)
  grind

theorem coeffsNeg (a : R) : coeffs (-a)=coeffs a := by
  funext n
  unfold coeffs; rw [Reflect.powEven]
end Clear

