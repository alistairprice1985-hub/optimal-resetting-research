import FixedBase

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments Arbor
namespace Prism.Horizon.Height
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {p a b c d e x y z Z r t s w v A B K D H L M q u δ : R} {n i j k : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R} {τ : Nat → R}
variable {P S V W X Y : R → Jet R} {U₀ V₀ W₀ X₀ Y₀ : Jet R}

/-- Small standardized height before the anchor forces both elasticities
below one fifth. Neither response derivative can yet reverse the rise. -/
theorem early (dp:0<d) (ep:0<e) (ap:0<A) (bp:0<B) (tp:0<t) (ts:t≤s)
    (xp:0≤x) (yp:0≤y) (hp:0<H)
    (price:8*s*H*d*e=p) (cap:4≤s*e*B) (u:A≤(1+t*(d*A))*x)
    (v:B≤(1+t*(e*B))*y) (lo:t*p*x*y≤H) :
    5*t*d*A≤1 := by
  have v' : 4*B≤5*s*e*B*y := by
    have h:=mul_le_mul_of_nonneg_right ts (le_of_lt (mul_pos ep bp))
    have :=mul_le_mul_of_nonneg_right (show 4*(1+t*(e*B))≤5*s*e*B by grind) yp
    grind
  have q : 6*t*d*x≤1 := by
    have pay := mul_le_mul_of_nonneg_left v' (mul_nonneg (le_of_lt
      (mul_pos (mul_pos tp dp) hp)) xp)
    have j := mul_le_mul_of_nonneg_right lo (le_of_lt bp)
    rw [←price] at j
    have ij := mul_pos hp bp
    apply (mul_le_mul_iff_of_pos_left ij).mp
    grind
  have u' := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos tp dp))
  have g := mul_le_mul_of_nonneg_right q (le_of_lt (mul_pos (mul_pos tp dp) ap))
  grind

theorem earlyLoss (ap:0<A) (bp:0<B) (tp:0<t)
    (xp:0≤x) (yp:0≤y) (dp:0<d) (ep:0<e) (hp:0<p)
    (cp:0<c) (ml:A+c*B≤H) (ts:t≤s)
    (price:8*s*H*d*e=p) (bal:64*e*H≤p*A) (bal':64*d*H≤p*B)
    (u:A≤(1+t*(d*A))*x) (v:B≤(1+t*(e*B))*y) :
    4*d*A*x≤p*x*y ∧ 4*c*e*B*y≤p*x*y := by
  have h:=mul_pos cp bp
  have a:=mul_le_mul_of_nonneg_left (show A≤H by grind) (le_of_lt dp)
  have b:=mul_le_mul_of_nonneg_left (show c*B≤H by grind) (le_of_lt ep)
  have q:=mul_le_mul_of_nonneg_right ts (le_of_lt (mul_pos (mul_pos
    (show 0<H by grind) dp) ep))
  have v₁:=mul_le_mul_of_nonneg_left a (le_of_lt (mul_pos tp ep))
  have v₂:=mul_le_mul_of_nonneg_left b (le_of_lt (mul_pos tp dp))
  have i:=Fixed.loss hp bp (le_of_lt (mul_pos dp ap)) xp yp v (by grind) (by grind)
  have j:=Fixed.loss hp ap (le_of_lt (mul_pos (mul_pos cp ep) bp)) yp xp u
    (by grind) (by grind)
  grind

#print axioms early
#print axioms earlyLoss

end Prism.Horizon.Height
