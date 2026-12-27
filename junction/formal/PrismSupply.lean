import PrismDivision
import PrismJoint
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
variable  {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

def twin (α β : R) (S₀ U₀ D₀ Y₀ : Table R) : Table R :=
  fun i x => side β S₀ D₀ i x+side α U₀ Y₀ i x

theorem twinLadder (α β : R) (a : Moments.Ladder S₀ n) (b : Moments.Ladder U₀ n)
    (c : Moments.Ladder D₀ n) (d : Moments.Ladder Y₀ n) :
    Moments.Ladder (twin α β S₀ U₀ D₀ Y₀) n := by
  intro i l
  apply (((sideLadder β a c) i l).add ((sideLadder α b d) i l)).eq
  intro x
  unfold twin
  grind

theorem twinScale (α β s : R) (S₀ U₀ D₀ Y₀ : Table R) :
    scaled s 1 (twin α β S₀ U₀ D₀ Y₀)=
      fun i => conv (scaled s 1 S₀) (scaled s β D₀) i+conv (scaled s 1 U₀) (scaled s α Y₀) i := by
  funext i
  rw [scaledProduct,scaledProduct]
  unfold Witness.scaled twin side Witness.mult
  grind

theorem probeNN (hs : 0<s) (a : 0<α) (g : Probe Y₀ i s X) :
    0≤scaled s α Y₀ i := by
  have y := g.positive
  have v := le_trans (High.pow_nn (show (0:R)≤2 by grind) i) (g.growth hs)
  have t := mul_le_mul_of_nonneg_left v (le_of_lt a)
  apply (mul_le_mul_iff_of_pos_left (show 0<2*X*s by
    exact mul_pos (by grind) hs)).mp
  unfold Witness.scaled at t ⊢
  grind

theorem slowSize (hs : 0<s) (a : 0<β) (q : β*x≤1)
    (p : ∀ i,0≤D₀ i s ∧ s^i*D₀ i s≤x) (n : Nat) :
    Small (scaled s β D₀) n (4^n) := by
  intro i hi
  have h := (p i).1
  have g := mul_le_mul_of_nonneg_left (p i).2 (le_of_lt a)
  have j := mul_le_mul_of_nonneg_left (le_trans g q) (High.pow_nn (by grind : (0:R)≤4) i)
  have l := High.pow_mono (by grind : (1:R)≤4) hi
  apply Abs.ofNonneg (mul_nonneg (mul_nonneg (le_of_lt a) (High.pow_nn (by grind) _)) h)
  rw [Moments.pow_mul_base]
  grind

#print axioms slowSize

end Prism
