import DepthValue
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

theorem reverseCost (p : 0<t) (d : R) (a : patch x) (b : patch y) (j : x≤y) :
    t*(y-x)≤rate t d y-rate t d x := by
  unfold patch at *
  have :=normSides x
  have :=normSides y
  have v:=rateId (show 0<lessY x by unfold lessY;grind) t d
  have w:=rateId (show 0<lessY y by unfold lessY;grind) t d
  unfold lessY plusY at v w
  have eq : (1-x)^2*(1-y)^2*(rate t d y-rate t d x)=4*t*(y-x)*(1-x*y):=by
    have :=congrArg (fun r=>(1-y)^2*r) v
    have :=congrArg (fun r=>(1-x)^2*r) w
    grind
  have sx:=mulWeak (show 0≤1-x by grind) (show 0≤1-x by grind)
    (show 1-x≤5/4 by grind) (show 1-x≤5/4 by grind)
  have sy:=mulWeak (show 0≤1-y by grind) (show 0≤1-y by grind)
    (show 1-y≤5/4 by grind) (show 1-y≤5/4 by grind)
  have sl:=mul_nonneg (show 0≤x+1/4 by grind) (show 0≤1/4-y by grind)
  have sr:=mul_nonneg (show 0≤1/4-x by grind) (show 0≤y+1/4 by grind)
  have d₀:=mulWeak (sq_nonneg (a:=1-x)) (sq_nonneg (a:=1-y))
    (show (1-x)^2≤5/4*(5/4) by grind) (show (1-y)^2≤5/4*(5/4) by grind)
  have dp:=mul_pos (show 0<1-x by grind) (show 0<1-x by grind)
  have dq:=mul_pos (show 0<1-y by grind) (show 0<1-y by grind)
  have dk:=mul_pos dp dq
  have e : 0≤t*(y-x):=mul_nonneg (le_of_lt p) (by grind)
  apply (mul_le_mul_iff_of_pos_left (show 0<(1-x)^2*(1-y)^2 by grind)).mp
  rw [eq]
  have :=mul_le_mul_of_nonneg_right (show (1-x)^2*(1-y)^2≤4*(1-x*y) by grind) e
  grind (ematch := 0)

theorem reversePrice (p : 0<t) (d : R) (a : patch x) (b : patch y) :
    t^2*(y-x)^2≤(rate t d y-rate t d x)^2 := by
  have aux {x y : R} (u : patch x) (v : patch y) (l : x≤y) :
      t^2*(y-x)^2≤(rate t d y-rate t d x)^2:=by
    have k:=reverseCost p d u v l
    have nn:=mul_nonneg (le_of_lt p) (show 0≤y-x by grind)
    have :=mulWeak nn nn k k
    grind (ematch := 0)
  rcases (show x≤y ∨ y≤x from le_total) with l|l
  · exact aux a b l
  have :=aux b a l
  grind (ematch := 0)

theorem reverseProduct (i : 0<t) (z : patch y) (w : PairedList (rate t d) qs τ)
    (m : ∀ j,j<2*qs.length → patch (τ j)) :
    t^(2*qs.length)*chain τ (2*qs.length) y≤prod qs (rate t d y) := by
  induction qs generalizing τ with
  | nil=>simp only [prod,List.length_nil,Nat.mul_zero,chain,Semiring.pow_zero,Semiring.one_mul];exact le_refl _
  | cons x xs ih =>
    obtain ⟨a,b,l⟩:=headPair w
    have u:=reversePrice i d (m 0 (by simp)) z
    rw [a] at u
    have v:=ih l (by intro j g;exact m (j+1+1) (by rw [List.length_cons];omega))
    have n₀:=mul_nonneg (sq_nonneg (a:=t)) (sq_nonneg (a:=y-τ 0))
    have q₁:=mul_le_mul_of_nonneg_left v n₀
    have q₂:=mul_le_mul_of_nonneg_right u (prodNN xs (rate t d y))
    rw [prod,List.length_cons,show 2*(xs.length+1)=2*xs.length+1+1 by omega,
      Semiring.pow_succ t,Semiring.pow_succ t,chain,chain,←b]
    grind (ematch := 0)

#print axioms reverseProduct
end Depth

end Optical.Taper
