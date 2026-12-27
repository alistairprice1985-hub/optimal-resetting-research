import SwitchBMAdd
import SwitchBounded
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}

namespace Exponential
variable (e : Exponential E)
include e

theorem inverse (x : R) : E x * E (-x) = 1 := by
  rw [←e.add,show x+ -x=0 by grind,e.zero]

theorem strict (l : x<y) : E x<E y := by
  have h := e.lower (y-x)
  have := mul_lt_mul_of_pos_left (show 1<E (y-x) by grind) (e.pos x)
  rw [←e.add,show x+(y-x)=y by grind] at this
  grind

theorem mono (l : x≤y) : E x≤E y := by
  by_cases h : x=y
  · rw [h]; exact le_refl _
  exact le_of_lt (e.strict (by grind))

theorem error (x : R) : 0≤E x-1-x ∧ E x-1-x≤x*x*(1+E x) := by
  have l := e.lower x
  have u := mul_le_mul_of_nonneg_left (e.lower (-x)) (le_of_lt (e.pos x))
  rw [e.inverse] at u
  have p : 0≤x*x := by have := sq_nonneg (a:=x); grind
  have := mul_nonneg p (le_of_lt (e.pos x))
  by_cases h : 0≤x
  · have := mul_le_mul_of_nonneg_left u h; grind
  have := mul_le_mul_of_nonneg_left l (show 0≤-x by grind); grind

theorem linear (a : R) :
    Diff (fun x => E (a*x)) (fun x => a*E (a*x)) := by
  intro x
  let U := fun h => (E (a*h)-1-a*h)/(h*h)
  obtain ⟨k,l,h⟩ := Design.Path.boxOf a
  have p : 0≤a*a := by have := sq_nonneg (a:=a); grind
  have b : Bdd (fun _ => U) := by
    have ep := e.pos k
    have z := mul_nonneg p (le_of_lt ep)
    refine ⟨1+a*a*(1+E k),by grind,?_⟩
    intro t r _ _ m n
    have q := (h.mul (show Design.Path.Box 1 r by unfold Design.Path.Box; grind)).2
    have u := e.mono (show a*r≤k by grind)
    have g : 0≤r*r := by have := sq_nonneg (a:=r); grind
    have v := mul_le_mul_of_nonneg_left u (mul_nonneg p g)
    by_cases w : r=0
    · subst r; unfold U; dsimp only; rw [show a*0=0 by grind,e.zero,Field.div_eq_mul_inv]; grind
    have d : 0<r*r := by
      by_cases y : 0<r
      · exact mul_pos y y
      have := mul_pos (show 0< -r by grind) (show 0< -r by grind); grind
    have c := e.error (a*r)
    have eq : U r*(r*r)=E (a*r)-1-a*r := denom d
    constructor <;> apply (mul_le_mul_iff_of_pos_right d).mp <;> grind
  refine ⟨_,(Bdd.const (E (a*x))).mul b,?_⟩
  intro r
  dsimp only; rw [show a*(x+r)=a*x+a*r by grind,e.add]
  by_cases w : r=0
  · subst r; rw [show a*0=0 by grind,e.zero]; grind
  have d : 0<r*r := by
    by_cases y : 0<r
    · exact mul_pos y y
    have := mul_pos (show 0< -r by grind) (show 0< -r by grind); grind
  have eq : U r*(r*r)=E (a*r)-1-a*r := denom d
  have := congrArg (·*E (a*x)) eq
  grind

end Exponential
#print axioms Exponential.linear
end Switch.BM
