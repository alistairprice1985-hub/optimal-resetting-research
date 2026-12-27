import SmoothNorm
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

/-- The Wronskian with the primitive term removed.
The derivative costs one extra factor of the rate. -/
noncomputable def fixedW (Z : Bridge.C R) (w v : R → R)
    (P Q J T : R → Bridge.C R) (x : R) :=
  P x*T x-Q x*J x-Z*real (I v x-I w x)*(P x*J x)

theorem fixedD (h : IV w₀ L Z P Q) (i : IV w₁ L Z J T)
    (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K) :
    CP L (fixedW Z w₀ w₁ P Q J T)
      (fun x => real 0-Z*real (I w₁ x-I w₀ x)*(Q x*J x+P x*T x)) := by
  have hc:=d₀.complete
  have u:=(h.position.times i.velocity hc).minus (h.velocity.times i.position hc) hc
  have q:=(Pr.primitive d₁.speed.variation hc).minus (Pr.primitive d₀.speed.variation hc) hc
  have v:=(Lens.scale hc (CP.scalar hc q) Z).times (h.position.times i.position hc) hc
  apply (u.minus v hc).change
  intro t _ _
  apply Bridge.ext <;>simp <;>grind

variable {u₀ v₀ : Bridge.C R}
theorem fixedOrigin (d₀ : Segment w₀ L K) (d₁ : Segment w₁ L K)
    (p : P 0=real 1) (q : J 0=real 1) (e : u₀=real 0-Q 0) (f : v₀=real 0-T 0) :
    fixedW Z w₀ w₁ P Q J T 0=u₀-v₀ := by
  unfold fixedW
  rw [p,q,d₀.speed.variation.zero d₀.complete (le_of_lt d₀.len),
    d₁.speed.variation.zero d₀.complete (le_of_lt d₀.len),e,f]
  apply Bridge.ext <;>simp <;>grind

theorem fixedEnd (p : Q L=real 0) (q : T L=real 0)
    (e : I w₁ L=I w₀ L) : fixedW Z w₀ w₁ P Q J T L=real 0 := by
  unfold fixedW
  rw [p,q,e]
  apply Bridge.ext <;>simp <;>grind

#print axioms fixedD

end Optical.Taper
