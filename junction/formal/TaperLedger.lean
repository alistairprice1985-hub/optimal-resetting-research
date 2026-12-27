import TaperRing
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

/-- Bounds on the two remaining pole coefficients after i nodes. -/
structure Ledger (δ : R) (i : Nat) (H B C : R) : Prop where
  size : 0≤H
  small : 8*H≤1
  lower : 1+H≤B+2*δ*(i:R)
  upper : B+H≤3+8*δ*(i:R)
  left : 0≤C
  right : C≤8*(i:R)

theorem splitBy (k : 0<a) (b : R) : ∃ c,a*c=b := by
  refine ⟨a⁻¹*b,?_⟩
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show a≠0 by grind),Semiring.one_mul]

theorem Ledger.first (d : 0≤δ) (e : 4*δ≤1) (x₀ : norm x≤δ)
    (_v : 0≤A) (l : 16*A≤1) (z₀ : norm z≤A)
    (h : H=2+A-norm (2+z)) (p : (1-x)*B=2+z) (q : (1-x)*C=B-1) :
    Ledger δ 1 H B C ∧ norm ((1-x)*C- -1)≤8 := by
  have xp:=normSides x
  have zp:=normSides z
  rw [normPos (by grind : 0≤2+z)] at h
  have xl : 0<1-x := by grind
  have b : 1≤B ∧ B≤3 := by
    exact ⟨(mul_le_mul_iff_of_pos_left xl).mp (by grind),
      (mul_le_mul_iff_of_pos_left xl).mp (by grind)⟩
  have w : 11≤8*B := by
    apply (mul_le_mul_iff_of_pos_left xl).mp
    grind
  have c : 0≤C ∧ C≤8 := by
    exact ⟨(mul_le_mul_iff_of_pos_left xl).mp (by grind),
      (mul_le_mul_iff_of_pos_left xl).mp (by grind)⟩
  have ub : B+H≤3 := by
    have := mul_le_mul_of_nonneg_left (show B≤3 by grind) (show 0≤δ by grind)
    have t := mul_le_mul_of_nonneg_right (show x≤δ by grind) (show 0≤B by grind)
    grind
  constructor
  · constructor <;> grind
  exact normOf (by grind) (by grind)

theorem Ledger.step (m : Ledger δ i H B C) (d : 0≤δ)
    (e : 4*δ*((i:R)+1)≤1) (x₀ : norm x≤δ) (z₀ : norm z≤H)
    (p : (1-x)*u=B+z) (q : (1-x)*v=C+u) :
    Ledger δ (i+1) (H-norm z) u v ∧ norm ((1-x)*v-C)≤8 := by
  obtain ⟨sn,sh,lb,ub,cl,cr⟩:=m
  have t := normSides x
  have s := normSides z
  have zn := normNN z
  have i₀ : 0≤(i:R) := cast_nn i
  have di := mul_nonneg d i₀
  have xp : 0<1-x := by grind
  have below : 1+(H-norm z)-2*δ*((i:R)+1)≤u := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    have a : 0≤1+(H-norm z)-2*δ*((i:R)+1) := by grind
    have := mul_le_mul_of_nonneg_right t.1 a
    have := mul_le_mul_of_nonneg_right x₀ a
    have := mul_le_mul_of_nonneg_left (show 1+(H-norm z)-2*δ*((i:R)+1)≤2 by grind) d
    grind
  have above : u≤3+8*δ*((i:R)+1)-(H-norm z) := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    have a : 0≤3+8*δ*((i:R)+1)-(H-norm z) := by grind
    have := mul_le_mul_of_nonneg_right (show x≤δ by grind) a
    have := mul_le_mul_of_nonneg_left (show 3+8*δ*((i:R)+1)-(H-norm z)≤8 by grind) d
    grind
  have l : 0≤v := (mul_le_mul_iff_of_pos_left xp).mp (by grind)
  have h : v≤8*((i:R)+1) := by
    apply (mul_le_mul_iff_of_pos_left xp).mp
    have := mul_le_mul_of_nonneg_right (show x≤δ by grind) (show 0≤(i:R)+1 by grind)
    grind
  constructor
  · constructor <;> grind
  exact normOf (by grind) (by grind)

end Optical.Taper
