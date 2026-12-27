import Harvest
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

variable {E₀:R→R}

theorem four (x:R) : 4*(x/4)=x:=by
  rw [Field.div_eq_mul_inv,show 4*(x*(4:R)⁻¹)=x*(4*4⁻¹) by grind,
    Field.mul_inv_cancel (show (4:R)≠0 by grind),Semiring.mul_one]

theorem chord (p : Switch.BM.Exponential E₀) (x₀ : 0≤x) (l : x≤y) :
    y*E₀ x≤x*E₀ y+(y-x) := by
  have i:=mul_le_mul_of_nonneg_left (p.lower (y-x)) (le_of_lt (p.pos x))
  rw [←p.add,show x+(y-x)=y by grind] at i
  have j:=mul_le_mul_of_nonneg_left (p.lower (-x)) (le_of_lt (p.pos x))
  rw [←p.add,show x+ -x=0 by grind,p.zero] at j
  have :=mul_le_mul_of_nonneg_left i x₀
  have :=mul_le_mul_of_nonneg_left j (show 0≤y-x by grind)
  grind (ematch := 0)

theorem compress (exp : Switch.BM.Exponential E₀) (lo : 1≤H) (hi : H^3≤M)
    (e : E₀ (H/4)≤M) (pos : 0<α) (u : α≤1) (pay : 1≤α*M) :
    ∃ D:R,1≤D ∧ α*H≤D ∧ D^3≤2*(α*M) ∧ E₀ (D/4)≤2*(α*M) ∧ E₀ (D/4)≤E₀ (H/4) := by
  have v:=four H
  have mono (D : R) (l : D≤H) : E₀ (D/4)≤E₀ (H/4):=by
    have :=four D
    have a:=exp.lower (H/4-D/4)
    have w:=mul_le_mul_of_nonneg_left (show 1≤E₀ (H/4-D/4) by grind) (le_of_lt (exp.pos (D/4)))
    rw [Semiring.mul_one,←exp.add,show D/4+(H/4-D/4)=H/4 by grind] at w
    exact w
  by_cases a : α*H≤1
  · refine ⟨1,le_refl _,a,by grind,?_,mono 1 lo⟩
    have :=four (1:R)
    have :=Harvest.bound exp (k:=1) (x:=1/4) (by grind)
    grind
  have p:=mul_le_mul_of_nonneg_right u (show 0≤H by grind)
  have q:=four (α*H)
  refine ⟨α*H,by grind,le_refl _,?_,?_,mono _ (by grind)⟩
  · have i:=mul_le_mul_of_nonneg_left hi (le_of_lt pos)
    have j:=mul_le_mul_of_nonneg_left (pow_le (show 0<α*H by grind)
      (show α*H≤H by grind) 2) (show 0≤α*H by grind)
    grind (ematch := 0)
  have t:=chord exp (by grind : 0≤α*H/4) (by grind : α*H/4≤H/4)
  have j:=mul_le_mul_of_nonneg_left e (show 0≤α*H/4 by grind)
  have l:=mul_le_mul_of_nonneg_left pay (show 0≤H/4 by grind)
  apply (mul_le_mul_iff_of_pos_left (show 0<H/4 by grind)).mp
  have i : α*H/4=α*(H/4):=by have :=congrArg (fun z=>α*z) v;grind
  rw [i] at t j
  grind (ematch := 0)
#print axioms compress
end Depth

end Optical.Taper
