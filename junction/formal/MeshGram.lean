import MeshLinear
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
open Cells
variable (p : Segment w L K)
noncomputable def gradient (n : Nat) : Test L :=
  Spec.mul (p.tau n)⁻¹ (p.tail (p.mode n))

theorem positionMatrix : Cells.Diagonal w p.mode (fun _ => 1) :=
  ⟨p.speed.variation,fun _ _ h => p.orth h,p.modeNorm⟩

theorem speedProduct (X Y : Test L) (a b : R) :
    J (fun _ => K) (Spec.mul a (p.tail X)) (Spec.mul b (p.tail Y)) L=K*a*b*p.B X Y := by
  have g := jm (regularC 1) (p.tail X) (p.tail Y)
  unfold B J
  rw [←g.scaleI p.complete (K*a*b) (endpoint (le_of_lt p.len))]
  apply (jm (regularC _) _ _).equalI (g.scale _) p.complete (endpoint (le_of_lt p.len))
  intro t _
  unfold mult Spec.mul
  grind

theorem speedMatrix : Cells.Diagonal (fun _ => K) p.gradient p.poles := by
  refine ⟨regularC K,?_,?_⟩
  · intro i j e
    unfold gradient
    rw [p.speedProduct,(p.modeEigen j).test,p.orth e]
    grind
  intro i
  unfold gradient poles
  rw [p.speedProduct,p.modeEnergy,Semiring.mul_assoc (K*(p.tau i)⁻¹),
    Field.inv_mul_cancel (by have := p.tauPos i; grind),Semiring.mul_one]

variable (v : Nat → R) (n : Nat)
noncomputable def position := combination p.mode v n
noncomputable def velocity := combination p.gradient v n

theorem positionLinear (n : Nat) (a t : R) :
    Count.Linear (fun v => a*(p.position v n).val t) :=
  Cells.linear p.mode n a t
theorem positionD : Pr L (p.position v n).val (p.velocity v n).val :=
  Cells.derivative v p.complete (fun j => (p.modeEigen j).primitive (p.tauPos _)) n

theorem gramMass :
    J w (p.position v n) (p.position v n) L=Bridge.normVec v n := by
  have l := p.positionMatrix.total v p.complete (le_of_lt p.len) n
  simp only [Semiring.one_mul] at l
  exact l

theorem gramSpeed :
    J (fun _ => K) (p.velocity v n) (p.velocity v n) L=
      partialSum (fun i => p.poles i*(v i)^2) n :=
  p.speedMatrix.total v p.complete (le_of_lt p.len) n

#print axioms gramMass
#print axioms gramSpeed
end Segment

end Short.RI
