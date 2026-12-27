import SwitchBounded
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

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}



variable {cs : List R} {M : R → R → R}

theorem preimage (l : 0<t) (x : R) : t*(t⁻¹*x)=x := by
  have e : t⁻¹*t=1 := by
    have := Critical.denom (x:=(1:R)) l
    simp only [Field.div_eq_mul_inv] at this; grind
  have := congrArg (·*x) e; grind

theorem preimage2 (l : 0<t) (x : R) : t⁻¹*(t*x)=x := by
  have := preimage l x; grind

theorem transfer (l : 0<t) (e : Schedule (fun c r => M c (t*r)) cs T) :
    Schedule M cs (fun r => T (t⁻¹*r)) := by
  induction e with
  | base => exact .base _
  | @add c a b S T cs _ low z ih =>
    have step (x : R) (m : Best (fun c r => M c (t*r)) T c x) :
        Best M (fun r => T (t⁻¹*r)) c (t*x) := by
      refine ⟨by dsimp only; rw [preimage2 l]; exact m.1,mul_nonneg (le_of_lt l) m.2.1,?_⟩
      intro y q p
      have h := m.2.2 _ q (mul_nonneg (le_of_lt (inv_pos_iff.mpr l)) p)
      dsimp only at h; rw [preimage l] at h; exact h
    refine Schedule.add ih low ⟨z.pos,fun x h => z.sub _ h,?_,?_,?_,step a z.tied,step b z.new⟩
    · intro x h
      have := mul_lt_mul_of_pos_left (z.later _ h) l; rw [preimage l] at this; exact this
    · intro x h d
      have := mul_lt_mul_of_pos_left (z.first _ h d) l; rw [preimage l] at this; exact this
    rw [preimage2 l]; exact z.left

open FiniteChain Permutations
theorem compactGeneral {Z : Mat R} {p : Nat → R → R} {is : List Nat}
    (hc : CompleteUnit R) (hZ : ∀ i j, Good (Z i j)) (hP : ∀ i, Good (p i))
    (nd : is.Nodup) (norm : normalized p is) (ok : Physical Z is p 0)
    (tp : 0<t) (cp : 0<c) (al : 0≤a) (ab : a<b) :
    ∃ x, a≤x ∧ x≤b ∧ ∀ y, a≤y → y≤b →
      withDelay Z is p 0 c (t*x) ≤ withDelay Z is p 0 c (t*y) := by
  have m := Minimal.freeze (degree _ hZ _ nd _ (validTerms R _ nd) _ hP norm).2 0
  have n := productPaid (ok.denominator nd norm) (lengthPositive norm) cp
  have u := mul_lt_mul_of_pos_left ab tp
  obtain ⟨x,l,q,d⟩ := Critical.attain hc u n.expr (Form.general m).expr
    (fun _ h _ => ok.positiveA nd norm (le_trans (mul_nonneg (le_of_lt tp) al) h))
  refine ⟨t⁻¹*x,?_,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left tp).mp; rw [preimage tp]; exact l
  · apply (mul_le_mul_iff_of_pos_left tp).mp; rw [preimage tp]; exact q
  intro y a b
  rw [preimage tp]
  exact d _ (mul_le_mul_of_nonneg_left a (le_of_lt tp)) (mul_le_mul_of_nonneg_left b (le_of_lt tp))

theorem reversed {x y p q k t : R}
    (l : 0<t) (h : 0<k) (u : 0<p) (v : 0<q)
    (i : (1+t*x)*p=k) (j : (1+t*y)*q=k) :
    x≤y ↔ q≤p := by
  have e : (1+t*x)*(p*q)=k*q := by have := congrArg (·*q) i; grind
  have f : (1+t*y)*(p*q)=k*p := by have := congrArg (·*p) j; grind
  have z : (1+t*x)*(p*q)≤(1+t*y)*(p*q) ↔ 1+t*x≤1+t*y :=
    mul_le_mul_iff_of_pos_right (mul_pos u v)
  have d : t*x≤t*y ↔ x≤y := mul_le_mul_iff_of_pos_left l
  have w : k*q≤k*p ↔ q≤p := mul_le_mul_iff_of_pos_left h
  grind

#print axioms transfer
end Path
end Switch.Design
