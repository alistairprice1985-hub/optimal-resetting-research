import SmoothRobin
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

theorem sumFlux (h : IV w₀ L Z P Q) (i : IV w₁ L Z J T)
    (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K)
    (j : 0≤Z.re) (q : Q L=real 0) (p : P 0=real 1) (k : T L=real 0) (l : J 0=real 1)
    (e : Inside L x) :
    mag (Q x*J x+P x*T x)≤4*(mag Z*K*L) := by
  have u:=gradBound h d₀ j q p e
  have v:=gradBound i d₁ j k l e
  have a:=relaxed h d₀.complete d₀.nn j q p e
  have b:=relaxed i d₁.complete d₁.nn j k l e
  have m:=magAdd (Q x*J x) (P x*T x)
  rw [magMul,magMul] at m
  have :=mul_le_mul_of_nonneg_left b (magNN (Q x))
  have :=mul_le_mul_of_nonneg_right a (magNN (T x))
  grind (ematch := 0)

def nearWeight (L e : R) (w v : R → R) :=
  ∀ x,Inside L x → -e≤I w x-I v x ∧ I w x-I v x≤e

theorem nearWeight.coefficient (s : nearWeight L e w₀ w₁) (Z : Bridge.C R) (j : Inside L x) :
    mag (Z*real (I w₁ x-I w₀ x))≤mag Z*e := by
  rw [magMul]
  have :=s x j
  exact mul_le_mul_of_nonneg_left (normOf (by grind) (by grind)) (magNN Z)

theorem fixedDelta (h : IV w₀ L Z P Q) (i : IV w₁ L Z J T)
    (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K)
    (j : 0≤Z.re) (q : Q L=real 0) (p : P 0=real 1) (k : T L=real 0) (l : J 0=real 1)
    (s : nearWeight L e w₀ w₁) (ep : 0≤e) :
    mag (fixedW Z w₀ w₁ P Q J T 0-fixedW Z w₀ w₁ P Q J T L)≤
      2*(mag Z*e*(4*(mag Z*K*L))*L) := by
  have a := magNN Z
  have t := mul_nonneg (mul_nonneg a (le_of_lt d₀.bound)) (le_of_lt d₀.len)
  refine cpFlip (fixedD h i d₀ d₁) d₀.complete ⟨le_refl _,le_of_lt d₀.len⟩ ?_
    (mul_nonneg (mul_nonneg a ep) (by grind))
  intro x u v
  have z : Inside L x:=⟨le_of_lt u,le_of_lt v⟩
  have m:=sumFlux h i d₀ d₁ j q p k l z
  refine le_trans (magSub _ _) ?_
  rw [magReal (le_refl _),magMul]
  have :=mulWeak (magNN _) (magNN _) (s.coefficient Z z) m
  grind (ematch := 0)
#print axioms fixedDelta

end Optical.Taper
