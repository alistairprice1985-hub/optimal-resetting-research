import ContactWeights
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

variable {qs : List R} {P s₀ V A₀ : R → R} {φ : (Nat → R) → R → R}

namespace Depth

def Cap (b B t x y : R) (qs : List R) (f : R→R) :=
  ∀ r, x<r → r<y →
    t^(2*qs.length)*(b*f r-B) ≤ 8*B*t*(13+32*((2*qs.length:Nat):R))*prod qs r

theorem capValue (ht : 0<t) (pb : 0<B) (p : patch y) (w : PairedList (rate t d) qs τ)
    (node : Nodes (band d n) δ τ n) (j : n=2*qs.length) (dim : 2≤(n:R))
    (h : b*M-B≤8*B*t*(13+32*(n:R))*chain τ n y) :
    t^(2*qs.length)*(b*M-B) ≤ 8*B*t*(13+32*((2*qs.length:Nat):R))*prod qs (rate t d y) := by
  have k (i : Nat) (l : i<2*qs.length) : patch (τ i):=by
    have v:=(node.inside i (by omega)).2
    have u:=node.small
    have :=mul_le_mul_of_nonneg_left dim node.left
    unfold patch;grind (ematch := 0)
  have s : 0≤8*B*t*(13+32*(n:R)) :=
    mul_nonneg (show 0≤8*B*t by have :=mul_pos pb ht;grind) (by grind)
  rw [j] at h s
  have q:=mul_le_mul_of_nonneg_left (reverseProduct ht p w k) s
  have a:=mul_le_mul_of_nonneg_left h (le_of_lt (power_pos ht (2*qs.length)))
  grind (ematch := 0)
#print axioms capValue
end Depth

end Optical.Taper
