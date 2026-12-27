import PrismResponse
import PrismCalm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

theorem enormous (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] : (131072:R)≤giant R := by
  unfold giant
  rw [Moments.pow_mul_exp]
  exact le_trans (show (131072:R)≤2^17 by grind)
    (High.pow_mono (by grind) (by omega))

theorem centerLower (p : 0<a) (q : a≤1) (hz : 1≤Z)
    (v : ∀ z : Bridge.C R,a≤4*z.re → mag z≤2*Z →
      mag (f₀ (z*z))≤(2^80)^100*(1+mag z)^100)
    (e : f₀ (real (a^2))=real x) : -(2^8192)≤x := by
  have h := v (real a) (by rw [realRe]; grind) (by rw [magReal (le_of_lt p)]; grind)
  rw [show real a*real a=real (a^2) by apply Bridge.ext <;> simp <;> grind,e,
    magReal (le_of_lt p)] at h
  have y := mul_le_mul_of_nonneg_left (Moments.pow_le (show 0<1+a by grind)
    (show 1+a≤2 by grind) 100)
    (High.pow_nn (High.pow_nn (show (0:R)≤2 by grind) 80) 100)
  have u := le_trans h y
  rw [Moments.pow_mul_exp,←Semiring.pow_add] at u
  have j := le_trans u (High.pow_mono (show (1:R)≤2 by grind) (show 80*100+100≤8192 by omega))
  have g := (coordinates (real x)).1.1
  rw [realRe] at g
  grind

theorem centerForce (n : β*operator (Witness.segment K S₀) M₀ s+β*c=1)
    (l : 0<β*c) (t : 2*E≤1)
    (j : rest K (β*c) β S₀ m U₀ Y₀ 0 s=β*operator (Witness.segment K S₀) M₀ s)
    (k : -(2^8192)≤operator (Witness.segment K S₀) (Moments.convolution U₀ Y₀) s)
    (q : Quiet (scaled s 1 (Witness.signal K β S₀ m)) N E) :
    1≤2*(β*c)*(1+2^8192) := by
  have r := restLaw K (β*c) β S₀ m U₀ Y₀ s
  unfold side at r
  rw [multOp,j] at r
  have y := (q.small 0 (by omega)).2
  rw [scaledZero,Semiring.one_mul] at y
  have := mul_le_mul_of_nonneg_left k (le_of_lt l)
  grind

#print axioms centerForce

end Prism
