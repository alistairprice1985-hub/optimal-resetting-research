import SmoothCoat
import OpticJoinFinal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

noncomputable def Coat.Y (F : Coat G₀ D X B K) (p : Nat → R) (r : R) : R := by
  classical
  exact if hp : Deck (2*n) (64*z) p then r*(F.solver p hp).model.rho r else 0

theorem Coat.Yeq (F : Coat G₀ D X B K) (hp : Deck (2*n) (64*z) p) (r : R) :
    F.Y p r=r*(F.solver p hp).model.rho r := by
  classical
  unfold Y; exact dif_pos hp

theorem Coat.mass (F : Coat G₀ D X B K) (hp : Deck (2*n) (64*z) p) :
    1024*B≤(F.seg p hp).mass := by
  change 1024*B≤I (F.speed p) X
  rw [F.same p hp]
  exact F.base.mass hp

theorem Coat.scalar (F : Coat G₀ D X B K) (hr : 0≤r) :
    Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p => F.Y p r) :=
  responseContinuous F.seg F.solver F.varying (fun _ q => F.Yeq q) hr

theorem Coat.lower {G : Join.Grid E₀ n z d s L (ε/2)}
    (F : Coat G D X B K) (hp : Deck (2*n) (64*z) p)
    (hr : 0≤r) (l : 1≤x) (j : x≤L) (eq : r*B=x^2-1) (f : x*d*(1-y)=1+y) :
    D*(x-1)*(1+(1+y)*Taper.read p (2*n) y)-D*ε*(x-1)≤F.Y p r := by
  have a:=F.base.lower hp hr l j eq f
  rw [F.base.Yeq hp] at a
  rw [F.Yeq hp]
  have u:=smoothReal (F.base.solver p hp) (F.solver p hp) hr (by grind : B*r=x^2-1)
    F.bp l j F.bound (F.close p hp)
  have v :=mul_le_mul_of_nonneg_right F.dp
    (mul_nonneg (le_of_lt G.ep) (show 0≤x-1 by grind))
  have k : ε=2*(ε/2):=by grind
  have :=congrArg (fun t => D*t*(x-1)) k
  grind (ematch := 0)

#print axioms Coat.lower
#print axioms Coat.scalar

end Optical.Taper
