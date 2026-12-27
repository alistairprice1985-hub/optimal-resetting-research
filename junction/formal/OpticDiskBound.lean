import OpticFlow
import OpticInstall
import LensArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Lattice Short.RI Short.Vol Lens
variable {E : R → R} {κ γ ε D K : R} {m N : Nat} {js : List (Tile R)} {H : Map R}
theorem Installed.diskFromPhase (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (p0 : Installed (synth a p m) N D (E (-2*(h*d))) t k B X K js)
    (pk : 0<k) (l : 1≤mag z) (pb : 0<B) (hz : 0≤(z*z-real 1).re)
    (small : 16*E (-2*(h*d)*z.re)^k≤1)
    (arm : Arm X (profile B js) H)
    (phase : ∃ F : R → C R, CP (h*d) F (fun t => real 2*z*F t) ∧
      F (h*d)=real 1 ∧ mag (F 0)=E (-2*(h*d)*z.re)) :
    mag (H (real B⁻¹*(z*z-real 1))-real D*(z*(real 1+valP p m u)-real 1)) ≤
      96*mag z*E (-2*(h*d)*z.re)^k+D*ε := by
  obtain ⟨F,r,q,w⟩ := phase
  have hc := p0.arm.complete
  have s := p0.certificate
  have a0 (J) (m : J∈js) : Phase J z (F 0) :=
    (s.clock J m).transfer hc c.exp (s.structureOK.2.length J m) r q
  obtain ⟨P,Q,A,a1,a2,t0⟩ := arm.scaled pb hz
  obtain ⟨U₀,U₁,A₀,b1,b2⟩ := neumann hc (le_of_lt p0.tail.len) p0.tail.speed pb hz
  have a3 : width js+(X-width js)=X := by grind
  have pd : 0≤D := by have := p0.plan.lower;grind
  rw [t0,←w]
  exact s.disk hc c g i j f g0 e0 w pd pk l (by rw [w];exact small)
    p0.fitted (fun _ _ _ => rfl) pb (le_of_lt p0.tail.len) a0
    (F:=P) (G:=Q) (by rw [a3];exact A) A₀ a1 (by rw [a3];exact a2) b1 b2
#print axioms Installed.diskFromPhase
end Optical
