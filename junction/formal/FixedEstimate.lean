import FixedFactors
import FixedMap
import FixedPath
import PrismPlane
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
variable {N i : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}


variable {p' s' v' w' x' y' : Map R}


theorem Scaled.fixedAxis (h : Scaled K x P f₀) (kp : 0<K) (tp : 0<t) :
    f₀ (real (K*t))=real (x*(P t).v) := by
  rw [h.realAxis _ (mul_pos kp tp),←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),
    Semiring.one_mul]

theorem Scaled.fixedSize (h : Scaled K x P f₀) (xn : 0≤x)
    (rel : (P (K⁻¹*mag z₀)).v≤A^100*(P s).v) :
    Witness.Size A 100 (x*(P s).v) (f₀ z₀) := by
  have v := mul_le_mul_of_nonneg_left rel xn
  exact le_trans (h.growth _) (by grind)

variable (j : Centered K s a P T T₁ T₂ U V p' s' v' w' x' y')
variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include j p₀

theorem Centered.axis (hc : CompleteUnit R) (k : 0<K) (ht : 0<t) :
    plane p' s' v' w' x' y' (real (K*t))=real (m 0 t-(P 0).v) := by
  unfold plane
  rw [j.basal.fixedAxis k ht,j.full.fixedAxis k ht,j.via.fixedAxis k ht,
    j.both.fixedAxis k ht,j.back.realAxis _ ht,j.side.realAxis _ ht,p₀.formula hc ht]
  have e := quantities k ((P t).v-(P 0).v) (T t).S.v (High.via (T₁ t) (T₂ t)).v
    (High.both (T₁ t) (T₂ t)).v (U t).v (V t).v t
  apply Bridge.ext <;> simp [residual] <;> grind

theorem Centered.bound (hc : CompleteUnit R) (hk : 1≤K) (hr : 0<r)
    (eq : 2*(φ₁ r+φ₂ r)=3) (sp : 0<s) (sr : s≤r) (ap : 0<a) (zp : 0<Z)
    (ae : a^2=K*s) (ze : Z^2=K*r) (z : C R)
    (l : a≤4*z.re) (u : mag z≤2*Z) :
    Witness.Size (256*mag z*mag z*(a^2)⁻¹) 105 (m 0 s-(P 0).v)
      (plane p' s' v' w' x' y' (z*z)) := by
  have k : 0<K := by grind
  obtain ⟨big,up,ub,rel,sz⟩ := fixedScale z k ap zp ae ze l u rfl
  obtain ⟨q,g,v,w⟩ := p₀.fixedPath hc hk hr eq sp sr up ub big rel
  have val := fixedProduct (j.basal.fixedSize zero_le_one q)
    (j.full.fixedSize (le_of_lt k) g) (j.via.fixedSize (le_of_lt k) v)
    (j.both.fixedSize (le_of_lt k) w) (j.back.growth z l) (j.side.growth z l) sz (by grind)
  rw [quantities k] at val
  rw [p₀.formula hc sp]
  unfold residual at val
  dsimp only at val
  unfold plane
  exact le_trans val (by grind)

#print axioms Centered.axis
#print axioms Centered.bound

end Prism
