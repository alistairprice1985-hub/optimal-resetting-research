import CorrectLens
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
namespace Reference
variable {L x k b : R} {w : R → R}
theorem integrate (hc : CompleteUnit R) (h : Reg L w) (n : Nat)
    (eq : ∀ t, Inside L t → k*w t=mono n t) (i : Inside L x) :
    (((n+1 : Nat):R)*k)*I w x=mono (n+1) x := by
  have z := (h.scale k).equalI (ofBV (powersBV L n)) hc i eq
  rw [h.scaleI hc k i] at z
  rw [Semiring.mul_assoc,z,integralPower hc n x i]

theorem twice (hc : CompleteUnit R) (h : Reg L w) (n : Nat)
    (eq : ∀ t, Inside L t → k*w t=mono n t) (i : Inside L x) :
    (((n+2 : Nat):R)*(((n+1 : Nat):R)*k))*I (I w) x=mono (n+2) x :=
  integrate hc (ofBV (h.map hc)) (n+1) (fun _ j => integrate hc h n eq j) i

theorem unitJets (hc : CompleteUnit R) (d : Density L (fun _ => 1)) (i : Inside L x) :
    2*Short.Angle.cosine (Short.RI.kernel hc d) x=x^2 ∧
    6*Short.Angle.sine (Short.RI.kernel hc d) x=x^3 ∧
    120*coeff (Short.RI.kernel hc d).op (mono 1) x 2=x^5 := by
  let w := fun _ : R => (1:R)
  have h (n : Nat) : Reg L (wt w (mono n)) := d.variation.mul (ofBV (powersBV L n))
  have l (n : Nat) (x : R) (j : Inside L x) := twice hc (h n) n (k:=1)
    (fun t _ => by unfold wt w;grind) j
  have a := l 0 x i
  have b := l 1 x i
  have p := ofBV (((ofBV ((h 1).map hc)).map hc))
  have r : Reg L (wt w (I (I (wt w (mono 1))))) := d.variation.mul p
  have c := twice hc r 3 (k:=6) (by
    intro t e
    have z := l 1 t e
    simp only [Semiring.natCast_succ,Semiring.natCast_zero] at z
    change 6*(1*I (I (wt w (mono 1))) t)=_
    grind) i
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at a b c
  change 2*I (I (wt w (mono 0))) x=mono 2 x ∧
    6*I (I (wt w (mono 1))) x=mono 3 x ∧
    120*I (I (wt w (I (I (wt w (mono 1)))))) x=mono 5 x
  grind
#print axioms unitJets
end Reference
end Correct
