import OpticInstall
import OpticConstant
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier Lattice
variable {E : R → R} {κ γ ε D K μ : R} {m N : Nat} {js : List (Tile R)}
theorem Installed.realBound (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : 1≤x) (j : x≤L)
    (f : u*(real 1+real d*real x)=real d*real x-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (p0 : Installed (synth a p m) N D (E (-2*(h*d))) t k B X K js)
    (sol : Solver p0.arm) (hr : 0≤r) (eq : r*B=x^2-1) :
    (real D*(real x*(real 1+valP p m u)-real 1)).re-D*ε*(x-1)≤r*sol.model.rho r := by
  obtain ⟨q⟩ := solverExists p0.tail
  obtain ⟨F,i1,i2,i3,i4⟩ := sol.traces hr
  obtain ⟨G,j1,j2,j3,_⟩ := q.traces hr
  have d0 : 0≤D := by have := p0.plan.lower;grind
  have T : Trace (fun _ => B*1024) (X-width js) K r (q.f r).val G :=
    ⟨p0.tail,hr,j1,j2,j3⟩
  rw [←i4]
  apply p0.certificate.interval p0.arm.complete c g i j f g0 e0 d0 p0.fitted
    (fun _ _ _ => rfl) p0.space _ T i2 _ eq
  · rw [show width js+(X-width js)=X by grind];exact i1
  rw [show width js+(X-width js)=X by grind];exact i3
#print axioms Installed.realBound
end Optical
