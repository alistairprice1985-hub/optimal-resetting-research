import VariationPattern
import VariationMultiplicity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
theorem Model.count (p : Model X Y m) (hc : CompleteUnit R) (q : Cross X Y 1)
    (r : Roots (Stationary m) n t l) : n≤2 := by
  by_cases z : n≤2
  · exact z
  have a := (r.range 0 (by omega)).1
  have b := (r.range 1 (by omega)).1
  have c := (r.range 2 (by omega)).1
  have d := r.mono 0 1 (by omega) (by omega)
  have e := r.mono 1 2 (by omega) (by omega)
  have f : m 1 (l 0)=0 := r.zero (i:=0) (by omega)
  have g : m 1 (l 1)=0 := r.zero (i:=1) (by omega)
  have h : m 1 (l 2)=0 := r.zero (i:=2) (by omega)
  have u := p.first a f
  have v := p.first b g
  have w := p.first c h
  by_cases i : l 0=l 1
  · have k : m 2 (l 0)=0 := r.vanish 0 1 (by omega) (by omega) i
    have x := p.second a f k
    by_cases j : l 0=l 2
    · have s : m 3 (l 0)=0 := r.vanish 0 2 (by omega) (by omega) j
      have y := p.third a f k s
      have := q.next _ a (by rw [x];exact le_refl _)
      grind
    have := (roots p.smooth hc q a (show l 0<l 2 by grind) u w).1
    grind
  have j := (roots p.smooth hc q a (show l 0<l 1 by grind) u v).2
  by_cases i : l 1=l 2
  · have k : m 2 (l 1)=0 := r.vanish 1 2 (by omega) (by omega) i
    have := p.second b g k
    grind
  have := (roots p.smooth hc q b (show l 1<l 2 by grind) v w).1
  grind

theorem Data.count (h : Data a c b v A C B f) (hc : CompleteUnit R)
    (lad : ∀ n,Ladder m n) (eq : ∀ x,0<x → f x=m 0 x)
    (r : Roots (Stationary m) n t l) : n≤2 := by
  obtain ⟨X,Y,p⟩ := source hc h
  have j : Model X Y m := ⟨p.smooth h hc,lad,fun _ hx=>by rw [p.base h hx,eq _ hx]⟩
  exact j.count hc (p.cross h hc) r

#print axioms Data.count
end Variation
