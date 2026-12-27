import FixedFrame

/-! Native units for two short arms. The shorter physical arm receives the
    larger optical scale when the available lengths differ. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t a b c d e h u v w A B D E K L X L₁ L₂ : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {n : Nat} {E₀ : R → R} {rev : Bool}

namespace ShortCost

theorem solve (a b : R) (ap : 0<a) (bp : 0<b) : ∃ z, 0<z ∧ a*z=b := by
  refine ⟨a⁻¹*b,mul_pos (inv_pos_iff.mpr ap) bp,?_⟩
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show a≠0 by grind),Semiring.one_mul]

theorem branchBounds (bp : 0<b) (cp : 0<c) (unit : b+c=1) (rev : Bool) :
    (b*c≤first rev b (b*c) ∧ first rev b (b*c)≤1) ∧
    (b*c≤last rev b (b*c) ∧ last rev b (b*c)≤1) := by
  have h := mul_le_mul_of_nonneg_left (show c≤1 by grind) (le_of_lt bp)
  cases rev <;> simp [first,last] <;> grind

theorem active (wp : 0<w) (wu : w≤1) (gp : 0<g) (eq : 2*q*g=1)
    (lo : b*c≤w) :
    ∃ κ₁,0<κ₁ ∧ w*g*κ₁=1 ∧ 2*q≤κ₁ ∧ b*c*κ₁≤2*q := by
  obtain ⟨k,p,r⟩ := solve _ 1 (mul_pos wp gp) zero_lt_one
  have f : w*k=2*q := by
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left gp).mp <;> grind
  have m := mul_le_mul_of_nonneg_right wu (le_of_lt p)
  have n := mul_le_mul_of_nonneg_right lo (le_of_lt p)
  exact ⟨k,p,r,by grind,by grind⟩

theorem passive (wp : 0<w) (wu : w≤1) (ap : 1≤a) (au : a≤2)
    (lo : b*c≤w) :
    ∃ κ₂,0<κ₂ ∧ w*a*κ₂=1 ∧ 1≤2*κ₂ ∧ b*c*κ₂≤1 := by
  obtain ⟨k,p,r⟩ := solve _ 1 (mul_pos wp (lt_of_lt_of_le zero_lt_one ap)) zero_lt_one
  have f := mul_le_mul_of_nonneg_right ap (le_of_lt (mul_pos wp p))
  have v := mul_le_mul_of_nonneg_right au (le_of_lt (mul_pos wp p))
  have m := mul_le_mul_of_nonneg_right wu (le_of_lt p)
  have n := mul_le_mul_of_nonneg_right lo (le_of_lt p)
  exact ⟨k,p,r,by grind,by grind⟩

theorem weights (xp : 0<X) (xe : X≤E) (ex : E^2≤X) :
    ∃ q g a, 1≤q ∧ X*q=E ∧ q^2*X≤1 ∧ 2*q*g=1 ∧ 0<g ∧ 2*g≤1 ∧
      a+g=2 ∧ 1≤a ∧ a≤2 := by
  obtain ⟨q,qp,r⟩ := solve X E xp (lt_of_lt_of_le xp xe)
  have low : 1≤q := (mul_le_mul_iff_of_pos_left xp).mp (by grind)
  have top : q^2*X≤1 := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    rw [←r] at ex
    grind
  obtain ⟨g,gp,v⟩ := solve (2*q) 1 (by grind) zero_lt_one
  have m := mul_le_mul_of_nonneg_right low (le_of_lt gp)
  exact ⟨q,g,2-g,low,r,top,v,gp,by grind,by grind,by grind,by grind⟩

theorem room (xp : 0<X) (lx : X≤first rev L₁ L₂) (le : E≤last rev L₁ L₂)
    (xe : X≤E) (ee : e₀≤E) (link : X*q=E) (qp : 1≤q)
    (k₁ : 2*q≤κ₁) (k₂ : 1≤2*κ₂) (w : 128*u≤e₀) :
    e₀≤128*(κ₁*first rev L₁ L₂-u) ∧ e₀≤128*(κ₂*last rev L₁ L₂-u) := by
  have h := mul_le_mul_of_nonneg_left lx (show 0≤κ₁ by grind)
  have i := mul_le_mul_of_nonneg_left le (show 0≤κ₂ by grind)
  have j := mul_le_mul_of_nonneg_right k₁ (le_of_lt xp)
  have k := mul_le_mul_of_nonneg_right k₂ (show 0≤E by grind)
  grind

end ShortCost
end Optical.Taper.Fixed
