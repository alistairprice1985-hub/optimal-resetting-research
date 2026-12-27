import OpticDiskBound
import LensPhase
import OpticContinuous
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
theorem Installed.disk (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (p0 : Installed (synth a p m) N D (E (-2*(h*d))) t k B X K js)
    (pk : 0<k) (l : 1≤mag z) (pb : 0<B) (hz : 0≤(z*z-real 1).re)
    (small : 16*E (-2*(h*d)*z.re)^k≤1)
    (arm : Arm X (profile B js) H)
    : mag (H (real B⁻¹*(z*z-real 1))-real D*(z*(real 1+valP p m u)-real 1)) ≤
      96*mag z*E (-2*(h*d)*z.re)^k+D*ε :=
  p0.diskFromPhase c g i j f g0 e0 pk l pb hz small arm
    (Lens.phase p0.arm.complete c.exp (le_of_lt (mul_pos c.clock.pos c.dp)) (lt_of_lt_of_le c.kp i))

theorem Installed.value {p : Nat → R} (o : Installed p n D y t k B X K js)
    (sol : Solver o.arm) (arm : Arm X (profile B js) H) (hr : 0≤r) :
    H (real r)=real (r*sol.model.rho r) := by
  obtain ⟨_,e,a,b,w⟩ := sol.traces hr
  rw [arm.physical o.arm.complete (le_of_lt o.arm.len) hr e a b,w]
#print axioms Installed.disk
#print axioms Installed.value
#print axioms Installed.realBound
#print axioms installedContinuous
#print axioms Plan.install
end Optical
