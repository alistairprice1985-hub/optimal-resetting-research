import SmoothPair
import LensReport
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Correct.Barrier
open Lens
variable {w₀ w₁ : R → R} {P Q J T : R → Bridge.C R} {Z : Bridge.C R}
variable {U V : Map R} {ε : R}

def modulus (r K L : R) := 1+8*r*K*L^2

theorem modulusPos (k : 0<K) (h : 0≤r) (L : R) : 0<modulus r K L := by
  have :=mul_nonneg (mul_nonneg h (le_of_lt k)) (sq_nonneg (a:=L))
  unfold modulus;grind

theorem pairLimit (h : IV w₀ L Z P Q) (i : IV w₁ L Z J T)
    (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K)
    (j : 0≤Z.re) (q : Q L=real 0) (p : P 0=real 1) (k : T L=real 0) (l : J 0=real 1)
    (s : nearWeight L e w₀ w₁) (ep : 0≤e) :
    mag ((real 0-Q 0)-(real 0-T 0))≤mag Z*e*modulus (mag Z) K L := by
  have t:=fixedDelta h i d₀ d₁ j q p k l s ep
  have y:=floorSub (fixedW Z w₀ w₁ P Q J T 0) (fixedW Z w₀ w₁ P Q J T L)
  have z:=endpoint (le_of_lt d₀.len)
  have a:=relaxed h d₀.complete d₀.nn j q p z
  have b:=relaxed i d₁.complete d₁.nn j k l z
  have m : mag (fixedW Z w₀ w₁ P Q J T L)≤mag Z*e := by
    unfold fixedW
    rw [q,k,show P L*real 0-real 0*J L=real 0 by apply Bridge.ext <;> simp <;> grind]
    refine le_trans (magSub _ _) ?_
    have v:=cprod (s.coefficient Z z) (cprod a b)
    rw [magReal (le_refl _)]
    grind (ematch := 0)
  have u:=le_trans y (show _≤2*(mag Z*e*(4*(mag Z*K*L))*L)+mag Z*e by grind (ematch := 0))
  rw [fixedOrigin d₀ d₁ p l rfl rfl] at u
  unfold modulus;grind (ematch := 0)

theorem armLimit (h : Arm L w₀ U) (i : Arm L w₁ V)
    (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K)
    (j : 0≤Z.re) (s : nearWeight L e w₀ w₁) (ep : 0≤e) :
    mag (U Z-V Z)≤mag Z*e*modulus (mag Z) K L := by
  obtain ⟨_,_,h',p,q,a⟩:=h.normalized _ j
  obtain ⟨_,_,i',l,k,b⟩:=i.normalized _ j
  rw [a,b]
  exact pairLimit h' i' d₀ d₁ j q p k l s ep

theorem realLimit {d₀ : Segment w₀ L K} {d₁ : Segment w₁ L K} (p : Solver d₀) (q : Solver d₁)
    (j : 0≤r) (s : nearWeight L e w₀ w₁) (ep : 0≤e) :
    norm (r*p.model.rho r-r*q.model.rho r)≤r*e*modulus r K L := by
  obtain ⟨U,h⟩:=arm d₀.complete d₀.speed (le_of_lt d₀.len)
  obtain ⟨V,i⟩:=arm d₁.complete d₁.speed (le_of_lt d₁.len)
  have a:=armLimit h i d₀ d₁ (Z:=real r) j s ep
  rw [h.solve p j,i.solve q j,magReal j,
    show real (r*p.model.rho r)-real (r*q.model.rho r)=real (r*p.model.rho r-r*q.model.rho r)
      by apply Bridge.ext <;>simp <;>grind] at a
  exact a
#print axioms armLimit
#print axioms realLimit

end Optical.Taper
