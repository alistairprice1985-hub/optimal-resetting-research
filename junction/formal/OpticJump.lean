import OpticLayer
import OpticMobius
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem jump (h : norm c<1) (i : mag U≤1) (e : (1+c)*l=(1-c)*L)
    (j : (1+c)*a=(1-c)*b) (p : Matched z L u (real b*v) U) :
    Matched z l u (real a*v) (phi c U) := by
  have nn : 0<1+c := by have := normSides c;grind
  have m : real (1+c)*minusMode z l u (real a*v)=
      minusMode z L u (real b*v)+real c*plusMode z L u (real b*v) := by
    unfold minusMode plusMode
    apply Bridge.ext <;> simp <;> grind
  have n : real (1+c)*plusMode z l u (real a*v)=
      plusMode z L u (real b*v)+real c*minusMode z L u (real b*v) := by
    unfold minusMode plusMode
    apply Bridge.ext <;> simp <;> grind
  unfold Matched at p ⊢
  apply Pole.cancel (q:=real (1+c)) (by rw [magReal (le_of_lt nn)];exact nn)
  rw [show ∀ x y : C R, x*y=y*x from fun _ _ => by apply Bridge.ext <;> simp <;> grind,
      show ∀ x y t : C R, x*y*t=x*(t*y) from fun _ _ _ => by apply Bridge.ext <;> simp <;> grind,
      m,n,p]
  let H := plusMode z L u (real b*v)
  rw [show H+real c*(U*H)=denom c U*H by unfold denom;apply Bridge.ext <;> simp <;> grind,
      show phi c U*(denom c U*H)=phi c U*denom c U*H by apply Bridge.ext <;> simp <;> grind,
      phiEq h i]
  apply Bridge.ext <;> simp <;> grind
#print axioms jump
end Optical
