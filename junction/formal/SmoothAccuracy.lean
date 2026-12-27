import SmoothEnvelope
import Lens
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

theorem reroute (h : Ode Z B w₀ X P Q) :
    IV w₀ X (Lens.rate B Z) P Q := by
  refine ⟨h.first,h.second.change ?_⟩
  intro t _ _
  unfold Lens.rate
  apply Bridge.ext <;>simp <;> grind

theorem transferCost {x y z : Bridge.C R} (i : 0≤c) (u : c≤1)
    (a : mag (real c*x-z)≤r) (b : mag (x-y)≤s) : mag (real c*y-z)≤r+s := by
  have m:= magSub (real c*x-z) (real c*(x-y))
  rw [show real c*x-z-real c*(x-y)=real c*y-z by apply Bridge.ext <;>simp <;>grind,
      magMul,magReal i] at m
  have :=mul_le_mul_of_nonneg_right u (magNN (x-y))
  grind

theorem smoothAccuracy {ξ : R} {p₀ : Nat → R} (p : Segment w₀ X K) (q : Segment w₁ X K)
    (o : 0<d) (l : 32*d≤1) (k : 0<B) (i : 80≤B*d^2)
    (j : Envelope L X K e ε) (h : nearWeight X e w₀ w₁) (a : 0≤c) (b : c≤1)
    (s : Accuracy B d X c ξ w₀ p₀ m) :
    Accuracy B d X c (ξ+ε) w₁ p₀ m := by
  intro u z t F G h₁ x y
  obtain ⟨P,Q,g,f,v⟩:=neumann p.complete (le_of_lt p.len) p.speed k t.acc
  have w:=pairLimit (reroute g) (reroute h₁) p q (t.nonnegative k) v f y x h (le_of_lt j.ep)
  have r:=j.cost (magNN (Lens.rate B z)) (by have :=t.cap o l k i;grind)
  have m:=transferCost a b (s u z t P Q g f v) (le_trans w r)
  have ep : 0≤ε:=le_trans (magNN _) (le_trans w r)
  have :=mul_le_mul_of_nonneg_right (show 1≤mag z by have :=t.control;grind) ep
  grind (ematch := 0)
#print axioms smoothAccuracy

end Optical.Taper
