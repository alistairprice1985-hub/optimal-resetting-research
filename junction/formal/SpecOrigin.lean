import SpecTail
import RegMass
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable {X : Test L} {p : Segment w L K}
theorem Eigen.left (e : p.Eigen s X) (hs : 0<s) : X.val 0=0 := by
  have i := e 0 ⟨le_refl _,le_of_lt p.len⟩
  rw [p.greenL] at i
  have := congrArg (fun z => s⁻¹*z) i
  dsimp only at this
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by grind)] at this
  grind

theorem Eigen.primitive (e : p.Eigen s X) (hs : 0<s) :
    Pr L X.val (fun t => s⁻¹*(p.tail X).val t) := by
  apply ((p.greenD X).scale p.complete s⁻¹).change
  intro t i
  rw [e t i,←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul]

theorem originA (p : Segment w L K) (k : Pr L X.val f) (l : X.val 0=1) :
    0<p.A X X := by
  have i : Inside L 0 := ⟨le_refl _,le_of_lt p.len⟩
  obtain ⟨δ,a,b⟩ := Arbor.localLow (k.scale p.complete 2) p.complete i
    (by rw [l]; grind : 1<2*X.val 0)
  obtain ⟨x,hx,s,t⟩ := smaller p.len a
  have d := jd p.complete p.speed.variation X X
  have h := (Pr.ident p.complete).compare (d.scale p.complete 4) p.complete
    (le_refl _) (le_of_lt hx) (le_of_lt s) (by
      intro z j m
      have u : Inside L z := ⟨j,le_trans m (le_of_lt s)⟩
      have o := b z u (by grind) (by grind)
      have := mul_le_mul_of_nonneg_right (p.speed.floor _ u) (sq_nonneg (a:=X.val z))
      have := mul_nonneg (show 0≤2*X.val z-1 by grind) (show 0≤2*X.val z+1 by grind)
      unfold mult
      grind)
  rw [jzero p.complete p.speed.variation (le_of_lt p.len)] at h
  have := (p.partialA X ⟨le_of_lt hx,le_of_lt s⟩).2
  grind

theorem originB (p : Segment w L K) (j : 0<p.A X X) (l : p.A X one=p.A X X) :
    0<p.B X X := by
  have k := p.interpolation X
  rw [l] at k
  have z := sqPos (v:=p.A X X) (by grind)
  have := mul_pos z z
  by_cases h : p.B X X=0
  · rw [h] at k; grind
  have := p.formB.nonneg X
  grind
#print axioms originB
end Segment

end Short.RI
