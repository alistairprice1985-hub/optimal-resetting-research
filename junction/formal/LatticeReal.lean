import LatticeSample
import LatticeDecay
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

variable {E : R → R}
open Switch.BM

theorem sampleReal (e : Exponential E) (o : 0<h) (i : 0≤d) (j : d≤B) :
    Sample h B (real d) (real (E (-2*h*d))) := by
  have t := mul_nonneg (le_of_lt o) i
  have f := mul_le_mul_of_nonneg_left j (le_of_lt o)
  have u := decayOne e (show 0≤2*h*d by grind)
  rw [show -(2*h*d)= -2*h*d by grind] at u
  refine ⟨by rw [magReal i];exact j,by rw [magReal (le_of_lt (e.pos _))];exact u.1,?_,?_⟩
  · rw [show ∀ x:R,real 1-real x=real (1-x) by intro x;apply Bridge.ext <;> simp <;> grind,
      magReal (by grind)]
    grind
  rw [show ∀ x:R,real 1-real x-real (2*h)*real d=real (1-x-2*h*d) by
    intro x;apply Bridge.ext <;> simp <;> grind]
  change norm _≤_
  have := mul_nonneg (show 0≤h*B-h*d by grind) (show 0≤h*B+h*d by grind)
  have := sq_nonneg (a:=h*B)
  apply normOf <;> grind

theorem realSamples (e : Exponential E) (o : 0<h) (i : 0<d) (l : 1≤x) (j : d*x≤B) :
    Samples h B (x-1) (real d*real x) (real d) (real (E (-2*(h*d)*x))) (real (E (-2*(h*d)))) := by
  have a := mul_le_mul_of_nonneg_left l (le_of_lt i)
  have g := mul_pos o i
  have f := mul_le_mul_of_nonneg_left (show d≤B by grind) (le_of_lt o)
  have y := mul_nonneg (show 0≤B by grind) (show 0≤x-1 by grind)
  have z := decayPair e (show 0≤2*(h*d) by grind) l
  rw [show -(2*(h*d))= -2*(h*d) by grind] at z
  rw [show real d*real x=real (d*x) by apply Bridge.ext <;>simp <;>grind]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show -2*(h*d)*x= -2*h*(d*x) by grind];exact sampleReal e o (by grind) j
  · rw [show -2*(h*d)= -2*h*d by grind];exact sampleReal e o (le_of_lt i) (by grind)
  · rw [show real (d*x)-real d=real (d*x-d) by apply Bridge.ext <;>simp <;>grind,magReal (by grind)]
    have := mul_le_mul_of_nonneg_right (show d≤B by grind) (show 0≤x-1 by grind)
    grind
  · rw [show ∀ a b:R,real a-real b=real (a-b) by intros;apply Bridge.ext <;>simp <;>grind]
    have := mul_le_mul_of_nonneg_right f (show 0≤x-1 by grind)
    have := mul_nonneg (le_of_lt o) y
    apply normOf <;> grind
  rw [show ∀ a b:R,(real 1-real a-real (2*h)*real (d*x))-(real 1-real b-real (2*h)*real d)=
      real (b-a-2*(h*d)*(x-1)) by intros;apply Bridge.ext <;>simp <;>grind]
  have r := mul_nonneg (sq_nonneg (a:=h)) (show 0≤x-1 by grind)
  have t := mulWeak (show 0≤d by grind) (show 0≤d*x by grind) (show d≤B by grind) j
  have := mul_le_mul_of_nonneg_right t r
  have := mul_nonneg (sq_nonneg (a:=B)) r
  apply normOf <;> grind
#print axioms realSamples
end Optical.Lattice
