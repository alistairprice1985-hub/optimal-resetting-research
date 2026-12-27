import TowerJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y a b : R} {f g : R → R}
theorem ip (h : 0 < x) : 0 < x⁻¹ := by
  have e := Field.inv_mul_cancel (show x ≠ 0 by grind)
  apply Classical.byContradiction
  intro bad
  have j := mul_le_mul_of_nonneg_left (show x⁻¹ ≤ 0 by grind) (show 0 ≤ x by grind)
  grind
theorem cancel (h : 0<x) (e : x*a≤x*b) : a≤b := by
  by_cases q : b<a
  · have := mul_lt_mul_of_pos_left q h
    grind
  grind
theorem inject (h : 0<x) (e : x*a=x*b) : a=b :=
  le_antisymm (cancel h (by grind)) (cancel h (by grind))

theorem inverseStep {d w h : R} (a : 0<x) (b : 0<y) (e : y=x+h*(d+h*w)) :
    y⁻¹=x⁻¹+h*(-d*(x⁻¹)^2+h*((x⁻¹)^2*((d*(d+h*w)-x*w)*y⁻¹))) := by
  have u := Field.mul_inv_cancel (a:=x) (by grind)
  have v := Field.mul_inv_cancel (a:=y) (by grind)
  apply inject b
  rw [v,show y*(x⁻¹+h*(-d*(x⁻¹)^2+h*((x⁻¹)^2*((d*(d+h*w)-x*w)*y⁻¹)))) =
    y*(x⁻¹-h*d*(x⁻¹)^2)+h^2*(x⁻¹)^2*(d*(d+h*w)-x*w)*(y*y⁻¹) by grind,v,e]
  grind
theorem reciprocal (d : Der f g) (p : ∀ x,0≤x → 0<f x ∧ f 0≤f x) :
    Der (fun x => (f x)⁻¹) (fun x => -g x*((f x)⁻¹)^2) := by
  classical
  intro x xp
  obtain ⟨l,lp,w,hw,e⟩ := d x xp
  obtain ⟨s,sp,sl,sx⟩ := smaller lp xp
  let v : Fn R := fun _ h => if 0<x+h then (f (x+h))⁻¹ else 0
  have a := (p 0 (le_refl _)).1
  have c := ip a
  have h : Bdd v := by
    refine ⟨_,c,?_⟩
    intro t r _ _ _ _
    unfold v
    split
    · rename_i hr
      obtain ⟨q,j⟩ := p _ (le_of_lt hr)
      have u := ip q
      have i := Field.mul_inv_cancel (a:=f 0) (by grind)
      have z := Field.mul_inv_cancel (a:=f (x+r)) (by grind)
      exact ⟨by grind,cancel q (by have := mul_le_mul_of_nonneg_right j (le_of_lt c);grind)⟩
    grind
  have b := ((Bdd.const (g x)).mul ((Bdd.const (g x)).add (Bdd.rate.mul hw))).add
      ((Bdd.const (f x)).mul hw).neg
  refine ⟨s,sp,_,(Bdd.const (((f x)⁻¹)^2)).mul (b.mul h),?_⟩
  intro r h1 h2
  have pos : 0<x+r := by grind
  dsimp only [v]
  rw [if_pos pos,inverseStep (p _ (le_of_lt xp)).1 (p _ (le_of_lt pos)).1 (e r (by grind) (by grind))]
  grind
#print axioms reciprocal
end Tower
