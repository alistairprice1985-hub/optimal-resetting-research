import ArborLadder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Moments

theorem reciprocalIdentity (p : 0<a) (q : 0<b) (e : b=a+t*(x+t*y)) :
    b⁻¹=a⁻¹+t*(-x*a⁻¹*a⁻¹+t*((x+t*y)*(x+t*y)*a⁻¹*a⁻¹*b⁻¹-y*a⁻¹*a⁻¹)) := by
  have i := Field.mul_inv_cancel (show a≠0 by grind)
  have j := Field.mul_inv_cancel (show b≠0 by grind)
  let v := x+t*y
  have s : b⁻¹=a⁻¹-t*v*a⁻¹*b⁻¹ := by
    have h := congrArg (fun z => z*a⁻¹*b⁻¹) e
    have := congrArg (fun z => z*b⁻¹) i
    have := congrArg (fun z => z*a⁻¹) j
    unfold v
    grind
  have l : b⁻¹=a⁻¹-t*v*a⁻¹*(a⁻¹-t*v*a⁻¹*b⁻¹) := by
    conv => rhs; rw [←s]
    exact s
  unfold v at l
  grind

theorem reciprocal (p : Der F f) (q : ∀ x, 0<x → 0<F x) :
    Der (fun x => (F x)⁻¹) (fun x => -f x*(F x)⁻¹*(F x)⁻¹) := by
  classical
  intro x hx
  obtain ⟨d,u,v,j,e⟩ := p _ hx
  have m := q _ hx
  let a : Fn R := fun i t => f x+t*v i t
  have k : Bdd a := (Bdd.const (f x)).add (Bdd.rate.mul j)
  obtain ⟨B,b,l⟩ := k
  obtain ⟨r,y,g,h⟩ := smaller u (zero_lt_one (R:=R))
  obtain ⟨δ,z,w,i⟩ := smaller y (mul_pos m (inv_pos_iff.mpr (show 0<2*B by grind)))
  have s := (lt_mul_inv_iff_mul_lt _ _ (show 0<2*B by grind)).mp i
  let J : Fn R := fun _ t => if -δ<t ∧ t<δ then (F (x+t))⁻¹ else 0
  have bound : ∀ t, -δ<t → t<δ → F x<2*F (x+t) := by
    intro t t1 t2
    obtain ⟨l1,l2⟩ := l 0 t (le_refl _) zero_le_one (by grind) (by grind)
    have k : -(δ*B)≤t*a 0 t := by
      by_cases h1 : 0≤t
      · have := mul_le_mul_of_nonneg_left l1 h1
        have := mul_le_mul_of_nonneg_right (le_of_lt t2) (le_of_lt b)
        grind
      have := mul_le_mul_of_nonneg_left l2 (show 0≤ -t by grind)
      have := mul_le_mul_of_nonneg_right (le_of_lt t1) (le_of_lt b)
      grind
    unfold a at k
    rw [e t (by grind) (by grind)]
    grind
  have v1 : Bdd J := by
    have pos := mul_pos (show (0:R)<2 by grind) (inv_pos_iff.mpr m)
    refine ⟨_,pos,?_⟩
    intro _ t _ _ _ _
    unfold J
    split
    · next hn =>
      have := bound t hn.1 hn.2
      have g1 : 0<F (x+t) := by grind
      have w1 := inv_pos_iff.mpr g1
      have w2 := mul_lt_mul_of_pos_right this w1
      have := Field.mul_inv_cancel (show F (x+t)≠0 by grind)
      have := Field.mul_inv_cancel (show F x≠0 by grind)
      exact ⟨by grind,(mul_le_mul_iff_of_pos_left m).mp (by grind)⟩
    grind
  have a1 : Bdd a := ⟨B,b,l⟩
  have h1 := Bdd.const (F x)⁻¹
  refine ⟨δ,z,_,(((((a1.mul a1).mul h1).mul h1).mul v1).add ((j.mul h1).mul h1).neg),?_⟩
  intro t t1 t2
  have k := bound t t1 t2
  dsimp only [J,a]
  rw [if_pos ⟨t1,t2⟩]
  have el := reciprocalIdentity m (show 0<F (x+t) by grind) (e t (by grind) (by grind))
  grind

#print axioms reciprocal

end Arbor
