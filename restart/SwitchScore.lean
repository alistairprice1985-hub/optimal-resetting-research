import SwitchDelay
import SwitchTune
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


def score (xs : List (Site R)) (τ H : R) (X : Nat → R) (c r : R) :=
  (time xs τ H r+lost τ H r+wave xs X r)/den (time xs τ H) c r

theorem denP (p : 0<τ) (h : 0≤H) (v : ValidList xs) (sm : 1000*(mass xs+H)≤1)
    (cp : 0<c) (l : 0≤r) : 0<den (time xs τ H) c r := by
  have := timeBounds p h v sm l
  have := mul_nonneg (le_of_lt cp) l
  exact mul_pos (by grind) (by grind)

theorem scoreEq (p : 0<τ) (h : 0≤H) (v : ValidList xs) (sm : 1000*(mass xs+H)≤1)
    (cp : 0<c) (l : 0≤r) :
    score xs τ H X c r*den (time xs τ H) c r=time xs τ H r+lost τ H r+wave xs X r :=
  denom (denP p h v sm cp l)

theorem profile (p : 0<τ) (h : 0≤H) (v : ValidList xs) (sm : 1000*(mass xs+H)≤1) :
    Shape (score xs τ H) (lost τ H) (time xs τ H) H xs := by
  refine ⟨fun _ l => lostBounds p h l,fun _ l => timeBounds p h v sm l,?_,?_⟩
  · intro X _ c cp
    apply cancelR (denP p h v sm cp (le_refl 0))
    rw [scoreEq p h v sm cp (le_refl 0)]
    have w : wave xs X 0=0 := by
      apply vanish; intro j _; unfold bump; simp only [Field.div_eq_mul_inv]; grind
    rw [w]; unfold lost den; simp only [Field.div_eq_mul_inv]; grind
  intro X _ c cp r l
  have := scoreEq (X:=X) p h v sm cp l
  unfold den at *; grind

theorem above (p : 0<τ) (b : 0<B) (v : ValidList xs)
    (sm : 1000*(mass xs+extra true B τ)≤1) (q : Cube X) (cp : 0<c) (bc : c≤B) :
    score xs τ (extra true B τ) X c 0 < score xs τ (extra true B τ) X c τ := by
  have j := profile p (extraNN true b p) v sm
  have l := le_of_lt p
  rw [j.initial X q _ cp]
  apply (mul_lt_mul_iff_of_pos_right (denP p (extraNN true b p) v sm cp l)).mp
  rw [scoreEq p (extraNN true b p) v sm cp l]
  have eq : lost τ (extra true B τ) τ=2*B*τ := by
    have r : 0<τ+τ := by grind
    apply cancelR r
    rw [show lost τ (extra true B τ) τ*(τ+τ)=extra true B τ*τ from denom r]
    simp only [extra,if_true]; grind
  rw [eq]
  have := (waveBound v q l).1
  have := mul_le_mul_of_nonneg_right (j.floor τ l).2 (le_of_lt (mul_pos cp p))
  have := mul_le_mul_of_nonneg_right bc l
  have := mul_pos cp p
  unfold den; grind

theorem dual {x y a b : R} (p : 0<a) (q : 0<b) (l : x*a=1) (r : y*b=1) :
    x≤y ↔ b≤a := by
  have e : x*(a*b)≤y*(a*b) ↔ x≤y := mul_le_mul_iff_of_pos_right (mul_pos p q)
  rw [←e]
  have := congrArg (·*b) l
  have := congrArg (·*a) r
  grind

#print axioms profile
#print axioms above
end Switch.Design
