import DepthWeights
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
namespace Depth
variable {qs : List R}

def Control (b B t x y : R) (qs : List R) (f : R→R) :=
  ∀ r, x<r → r<y →
    B*t*prod qs r ≤ 768*(32*t)^(2*qs.length)*(b*f r-B)

theorem value (ht : 0<t) (pb : 0<B) (p : patch y) (w : PairedList (rate t d) qs τ)
    (node : Nodes (band d n) δ τ n) (j : n=2*qs.length) (dim : 2≤(n:R))
    (h : B*t*chain τ n y≤768*(b*M-B)) :
    B*t*prod qs (rate t d y)≤768*(32*t)^(2*qs.length)*(b*M-B) := by
  have k (i : Nat) (l : i<2*qs.length) : patch (τ i):=by
    have v:=(node.inside i (by omega)).2
    have u:=node.small
    have :=mul_le_mul_of_nonneg_left dim node.left
    unfold patch;grind (ematch := 0)
  have q:=mul_le_mul_of_nonneg_left (compare ht p w k) (le_of_lt (mul_pos pb ht))
  rw [j] at h
  have a:=mul_le_mul_of_nonneg_left h
    (le_of_lt (power_pos (show 0<32*t by grind) (2*qs.length)))
  grind (ematch := 0)
#print axioms value
end Depth

end Optical.Taper
