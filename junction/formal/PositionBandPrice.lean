import PositionReservePrice
import RippleChart

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper Ripple Switch.BM
namespace PositionBand
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J E : R → R}
variable {Z : Nat → R} {θ φ : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}
variable {ξ ζ η κ a₁ a₂ B₁ B₂ τ : R}
variable {D₀ : Nat → R} {v₀ v₁ v₂ : Nat → R → R}

/-- Keep the leading term bilinear when the two core lengths differ. -/
theorem billFormula (x : a₁*(r*ρ)=η*H) (y : a₂*(r*σ)=η*V) (P S Q W : R) :
    r*(bill r P S Q W ρ σ*a₁*a₂) =
      r*P*a₁*a₂ + S*a₂*η*H + Q*a₁*η*V + W*η^2*(H*V) := by
  rw [show S*a₂*η*H=S*a₂*(η*H) by grind,
      show Q*a₁*η*V=Q*a₁*(η*V) by grind,
      show W*η^2*(H*V)=W*(η*H)*(η*V) by grind,←x,←y]
  unfold bill
  grind

theorem wallPrice (l : Position.Bounds b c r P S V W) (rp : 0<r) (yp : 0<η)
    (ap : 0<a₁) (bp : 0<a₂) (e : η^2=T*r)
    (x : a₁*(r*ρ)=η*H) (y : a₂*(r*σ)=η*D) (hp : 0<H) (dp : 0<D)
    (x₁ : 1-α≤H) (x₂ : 1-α≤D) (tiny : 1024*α≤1) :
    (1-2*α)*(T*b*c)≤bill r P S V W ρ σ*a₁*a₂ := by
  have h : 1-2*α≤H*D := by
    have := product (show 0≤1-α by grind) (show 0≤1-α by grind) x₁ x₂
    have := sq_nonneg (a:=α)
    grind
  have v := mul_nonneg (mul_nonneg (le_of_lt rp) l.origin) (le_of_lt (mul_pos ap bp))
  have s := mul_pos (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one l.path) bp) yp) hp
  have j := mul_pos (mul_pos (mul_pos (lt_of_lt_of_le l.last l.bend) ap) yp) dp
  have q₁ := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos (mul_pos l.left l.last) (Robust.psq yp)))
  have q₂ := mul_le_mul_of_nonneg_right l.cross (le_of_lt (mul_pos (Robust.psq yp) (mul_pos hp dp)))
  apply (mul_le_mul_iff_of_pos_left rp).mp
  rw [billFormula x y]
  have z := congrArg (fun t => t*(b*c)*(1-2*α)) e
  grind (ematch := 0)

theorem overprice (l : Position.Bounds b c r P S V W) (rp : 0<r) (yp : 0<η)
    (ap : 0<a₁) (bp : 0<a₂) (u₁ : 4*a₁≤b) (u₂ : 4*a₂≤b)
    (hp : 0<H) (dp : 0<D) (h₁ : H≤1) (h₂ : D≤1)
    (low : 4*r≤1) (large : 1≤η) :
    r*P*a₁*a₂+S*a₂*η*H+V*a₁*η*D≤2*b*η := by
  obtain ⟨p,s,v,_⟩ := l.low rp low
  have j : 4*a₁≤1 := by have := l.last;have := l.unit;grind
  have v₁ : r*P≤1 := by
    have := mul_le_mul_of_nonneg_left p (le_of_lt rp)
    grind
  have v₂ : r*P*a₁*a₂≤b*η := by
    have := mul_le_mul_of_nonneg_right v₁ (le_of_lt (mul_pos ap bp))
    have := mul_le_mul_of_nonneg_right j (le_of_lt bp)
    have := mul_le_mul_of_nonneg_left large (le_of_lt l.left)
    grind
  have k₁ := mul_le_mul_of_nonneg_left (show S*H≤2 by
    have := mul_le_mul_of_nonneg_right s (le_of_lt hp)
    grind) (le_of_lt bp)
  have k₂ := mul_le_mul_of_nonneg_left (show V*D≤2 by
    have := mul_le_mul_of_nonneg_right v (le_of_lt dp)
    grind) (le_of_lt ap)
  have := mul_le_mul_of_nonneg_left (show a₂*(S*H)+a₁*(V*D)≤b by grind) (le_of_lt yp)
  grind

theorem dipPrice (l : Position.Bounds b c r P S V W) (sharp : W≤(1+6*r)*(b*c))
    (rp : 0<r) (yp : 0<η) (ap : 0<a₁) (bp : 0<a₂) (u₁ : 4*a₁≤b) (u₂ : 4*a₂≤b)
    (e : η^2=T*r) (x : a₁*(r*ρ)=η*H) (y : a₂*(r*σ)=η*D)
    (hp : 0<H) (dp : 0<D) (x₁ : H≤1-120*α) (x₂ : D≤1-120*α)
    (_tiny : 1024*α≤1) (small : r≤α) (big : 1≤α*(c*η)) :
    bill r P S V W ρ σ*a₁*a₂ < (1-4*α)*(T*b*c) := by
  have left := l.left
  have last := l.last
  have large : 1≤η := by
    have v := mul_le_mul_of_nonneg_right (show c≤1 by have := l.unit;grind) (le_of_lt yp)
    have w := mul_le_mul_of_nonneg_right (show α≤1 by grind) (le_of_lt (mul_pos last yp))
    grind
  have o := overprice l rp yp ap bp u₁ u₂ hp dp (by grind) (by grind) (by grind) large
  have i := mul_le_mul_of_nonneg_left big (le_of_lt (mul_pos left yp))
  have d : (1+6*r)*(H*D)≤1-114*α := by
    have := product (le_of_lt hp) (le_of_lt dp) x₁ (show D≤1 by grind)
    have := mul_le_mul_of_nonneg_left (show H*D≤1 by grind) (le_of_lt rp)
    grind
  have v := mul_le_mul_of_nonneg_left d (le_of_lt (mul_pos (mul_pos left last) (Robust.psq yp)))
  have w := mul_le_mul_of_nonneg_right sharp (le_of_lt (mul_pos (Robust.psq yp) (mul_pos hp dp)))
  have z := congrArg (fun t => t*(b*c)*(1-4*α)) e
  have j := mul_pos (lt_of_lt_of_le rp small) (mul_pos (mul_pos left last) (Robust.psq yp))
  apply (mul_lt_mul_iff_of_pos_left rp).mp
  rw [billFormula x y]
  grind (ematch := 0)

#print axioms wallPrice
#print axioms dipPrice

end PositionBand
