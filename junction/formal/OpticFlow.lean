import OpticChain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.Vol Short.RI
variable {J : Tile R} {E : R → R} {F : R → C R}
theorem Calibrated.transfer (p : Calibrated J (E (-2*s))) (hc : CompleteUnit R)
    (e : Switch.BM.Exponential E) (l : 0≤J.len)
    (q : CP s F (fun t => real 2*z*F t)) (m : F s=real 1) :
    Phase J z (F 0) := by
  obtain ⟨_,_,j,k,d⟩ := q
  have a := p.clock e rfl
  have b := p.1.zero hc l
  have i := Pr.primitive p.1 hc
  have o : Nonneg J.len J.σ := fun x t => le_of_lt (p.2.1 x t)
  have x := j.bv hc
  have y := k.bv hc
  have u := subBV (scaleBV (real 2*z).re x) (scaleBV (real 2*z).im y)
  have v := plusBV (scaleBV (real 2*z).re y) (scaleBV (real 2*z).im x)
  have r := repair hc j (ofBV u) (fun t i l => (d t i l).1.symm)
  have w := repair hc k (ofBV v) (fun t i l => (d t i l).2.symm)
  refine ⟨fun t => F (I J.σ t),?_,by dsimp only;rw [b],by dsimp only;rw [a,m]⟩
  refine ⟨_,_,chain hc r u i o b a,chain hc w v i o b a,?_⟩
  intro t _ _
  simp only [mulRe,mulIm,realRe,realIm]
  grind
#print axioms Calibrated.transfer
end Optical
