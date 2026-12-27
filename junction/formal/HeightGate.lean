import HeightEarly
import HeightDerivative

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

theorem riseBefore (tp:0<t) (ts:t≤s) (cp:0<c) (dp:0<d) (ep:0<e)
    (ap:0<A) (bp:0<B) (ml:A+c*B≤H)
    (price:8*s*H*d*e=p) (bal:64*e*H≤p*A) (bal':64*d*H≤p*B)
    (px:0<X₀.v) (py:0<Y₀.v)
    (u:A≤(1+t*(d*A))*X₀.v) (v:B≤(1+t*(e*B))*Y₀.v)
    (x₁:-X₀.d≤d*A*X₀.v) (y₁:-Y₀.d≤e*B*Y₀.v)
    (s₁:1≤U₀.v) (s₂:U₀.v-1≤t*U₀.d)
    (v₁:c≤V₀.v) (v₂:V₀.v-c≤t*V₀.d) (wp:p≤W₀.v) (wd:0≤W₀.d)
    (pd:0≤(P t).d) (lo:t*p*X₀.v*Y₀.v≤H) :
    0<(YLow.mean t (P t) U₀ V₀ W₀ X₀ Y₀).d := by
  have hp:0<H:=by have := mul_pos cp bp;grind
  have sp:=lt_of_lt_of_le tp ts
  have p₀:0<p:=by rw [←price];exact mul_pos (mul_pos (mul_pos (mul_pos (by grind) sp) hp) dp) ep
  have a:=mul_pos ep hp
  have b:=mul_pos dp hp
  have ee:=Fixed.scaleLower p₀ sp ep (e:=d) (M:=H) (by grind) (A:=B) (by grind)
  have dd:=Fixed.scaleLower p₀ sp dp price (A:=A) (by grind)
  have hx:=le_of_lt px
  have hy:=le_of_lt py
  have i:=early dp ep ap bp tp ts hx hy hp price ee u v lo
  have j:=early ep dp bp ap tp ts hy hx hp (show 8*s*H*e*d=p by grind) dd v u (by grind)
  obtain ⟨l,r⟩:=earlyLoss ap bp tp hx hy dp ep p₀ cp ml ts price bal bal' u v
  exact upSlope p₀ tp cp px py s₁ s₂ v₁ v₂ wp wd pd x₁ (by grind) y₁ (by grind)
    (by grind) (by grind)

theorem fixedPricePoint (cp:0<c) (dp:0<d) (ep:0<e) (sp:0<s)
    (ap:0<A) (bp:0<B) (ml:A+c*B≤H)
    (price:8*s*H*d*e=p) (bal:64*e*H≤p*A) (bal':64*d*H≤p*B)
    (u:A≤(1+s*(d*A))*x) (v:B≤(1+s*(e*B))*y)
    (hx:0≤x) (hy:0≤y) (l:s*p*x*y≤t) :
    4*H≤t := by
  have hp:0<H:=by have := mul_pos cp bp;grind
  have p₀:0<p:=by rw [←price];exact mul_pos (mul_pos (mul_pos (mul_pos (by grind) sp) hp) dp) ep
  have a:=mul_pos ep hp
  have b:=mul_pos dp hp
  have ee:=Fixed.scaleLower p₀ sp ep (e:=d) (M:=H) (by grind) (A:=B) (by grind)
  have dd:=Fixed.scaleLower p₀ sp dp price (A:=A) (by grind)
  have i:=Fixed.fraction ap hx dd u
  have j:=Fixed.fraction bp hy ee v
  have k:=YLow.product (show (0:R)≤4 by grind) (show (0:R)≤4 by grind) i j
  have w:=mul_le_mul_of_nonneg_left k (le_of_lt hp)
  rw [←price] at l
  grind

#print axioms riseBefore
#print axioms fixedPricePoint

end Prism.Horizon.Height
