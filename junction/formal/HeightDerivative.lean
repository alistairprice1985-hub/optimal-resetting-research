import HeightSlope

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

theorem elastic (tp:0<t) (xp:0≤X₀.v) (u:-X₀.d≤a*X₀.v)
    (cap:5*t*a≤1) : 0≤X₀.v+5*t*X₀.d ∧ 0≤X₀.v+t*X₀.d := by
  have :=mul_le_mul_of_nonneg_left u (le_of_lt tp)
  have :=mul_le_mul_of_nonneg_right cap xp
  grind

theorem crossHeight (tp:0<t) (p₀:0<p) (wp:p≤W₀.v) (wd:0≤W₀.d)
    (xp:0<X₀.v) (yp:0<Y₀.v) (a:0≤X₀.v+5*t*X₀.d)
    (b:0≤Y₀.v+5*t*Y₀.d) :
    3*p*X₀.v*Y₀.v≤5*(W₀.d*t*X₀.v*Y₀.v+
      W₀.v*(X₀.v*Y₀.v+t*X₀.d*Y₀.v+t*X₀.v*Y₀.d)) := by
  have u:=mul_nonneg a (le_of_lt yp)
  have v:=mul_nonneg b (le_of_lt xp)
  have h:=mul_nonneg wd (le_of_lt (mul_pos (mul_pos tp xp) yp))
  have i:=mul_le_mul_of_nonneg_right wp (le_of_lt (mul_pos xp yp))
  have j:=mul_le_mul_of_nonneg_left
    (show 3*X₀.v*Y₀.v≤5*(X₀.v*Y₀.v+t*X₀.d*Y₀.v+t*X₀.v*Y₀.d) by grind)
    (le_of_lt (lt_of_lt_of_le p₀ wp))
  grind

theorem upSlope (p₀:0<p) (tp:0<t) (cp:0<c) (xp:0<X₀.v) (yp:0<Y₀.v)
    (s₁:1≤U₀.v) (s₂:U₀.v-1≤t*U₀.d)
    (v₁:c≤V₀.v) (v₂:V₀.v-c≤t*V₀.d) (wp:p≤W₀.v) (wd:0≤W₀.d)
    (pd:0≤(P t).d)
    (x₁:-X₀.d≤a*X₀.v) (x₂:5*t*a≤1)
    (y₁:-Y₀.d≤b*Y₀.v) (y₂:5*t*b≤1)
    (l:4*a*X₀.v≤p*X₀.v*Y₀.v) (r:4*c*b*Y₀.v≤p*X₀.v*Y₀.v) :
    0<(YLow.mean t (P t) U₀ V₀ W₀ X₀ Y₀).d := by
  obtain ⟨i,j⟩:=elastic tp (le_of_lt xp) x₁ x₂
  obtain ⟨u,v⟩:=elastic tp (le_of_lt yp) y₁ y₂
  have c₁:=slopeSingle tp s₁ s₂ (le_of_lt xp) j
  have c₂:=slopeSingle tp v₁ v₂ (le_of_lt yp) v
  have c₃:=crossHeight tp p₀ wp wd xp yp i u
  have c₄:=mul_le_mul_of_nonneg_left y₁ (le_of_lt cp)
  have c₅:=mul_pos (mul_pos p₀ xp) yp
  simp only [YLow.mean,YLow.interval,YLow.junction,YLow.add,YLow.times,YLow.rate]
  grind

#print axioms upSlope

end Prism.Horizon.Height
