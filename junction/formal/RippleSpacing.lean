import RippleKernel

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

attribute [local instance] Classical.propDecidable
structure Spacing (M u : R) : Prop where
  floor : 1≤M
  big : 1<u
  top : u≤2
  law : M*(u-1)=1

noncomputable def lowPay (M u x : R) :=
  if u*x≤1 then x*(1-x)⁻¹ else M

noncomputable def highPay (M u x : R) :=
  if u≤x then (x-1)⁻¹ else M

noncomputable def pay (M u x : R) := lowPay M u x-highPay M u (u^2*x)

namespace Spacing
variable (p : Spacing M u)
include p

theorem mp : 0<M := lt_of_lt_of_le zero_lt_one p.floor
theorem up : 0<u := lt_trans zero_lt_one p.big

theorem square : 1<u^2 ∧ u^2≤4 ∧ M*(u^2-1)=u+1 := by
  have := mul_lt_mul_of_pos_left p.big p.up
  have := product (le_of_lt p.up) (le_of_lt p.up) p.top p.top
  have := congrArg (fun x => x*(u+1)) p.law
  have := p.big
  grind

theorem lowCut (l : u*x≤1) (h : 0<x) : x<1 ∧ x≤M*(1-x) ∧ M*(1-x)*(u+1)≥1 := by
  have := mul_lt_mul_of_pos_right p.big h
  have t := mul_le_mul_of_nonneg_left l (le_of_lt p.mp)
  have a := congrArg (fun y => x*y) p.law
  have q := mul_le_mul_of_nonneg_left (show x≤M*(1-x) by grind)
    (show 0≤u+1 by have := p.big;grind)
  have z := mul_le_mul_of_nonneg_right p.floor (show 0≤1-x by grind)
  have i := mul_lt_mul_of_pos_right p.big (mul_pos p.mp (show 0<1-x by grind))
  grind

theorem lowRange (h : 0<x) : 0≤lowPay M u x ∧ lowPay M u x≤M := by
  unfold lowPay
  split
  next l =>
    obtain ⟨w,h₁,_⟩ := p.lowCut l h
    have r := inv_pos_iff.mpr (show 0<1-x by grind)
    refine ⟨le_of_lt (mul_pos h r),?_⟩
    have := mul_le_mul_of_nonneg_right h₁ (le_of_lt r)
    rw [Semiring.mul_assoc M,Field.mul_inv_cancel (by grind)] at this
    grind
  exact ⟨le_of_lt p.mp,le_refl _⟩

theorem highRange (x : R) : 0≤highPay M u x ∧ highPay M u x≤M := by
  unfold highPay
  split
  next l =>
    have v : 0<x-1 := by have := p.big;grind
    refine ⟨le_of_lt (inv_pos_iff.mpr v),?_⟩
    apply (mul_le_mul_iff_of_pos_left v).mp
    rw [Field.mul_inv_cancel (by grind)]
    have := mul_le_mul_of_nonneg_left l (le_of_lt p.mp)
    have := p.law;grind
  exact ⟨le_of_lt p.mp,le_refl _⟩

theorem range (h : 0<x) : -M≤pay M u x ∧ pay M u x≤M := by
  have := p.lowRange h
  have := p.highRange (u^2*x)
  unfold pay;grind

end Spacing
end Ripple

