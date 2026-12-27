import VariationExclude
import VariationCount
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
theorem Data.localUnique (h : Data a c b v A C B f) (hc : CompleteUnit R)
    (i : 0<x) (j : 0<y) (u : Prism.LocalMinimum f x) (w : Prism.LocalMinimum f y) : x=y := by
  obtain ⟨X,Y,p⟩ := source hc h
  have q := p.smooth h hc
  have g := p.cross h hc
  have e := fun x (l : 0<x)=> p.equal h q l
  by_cases a : x<y
  · exact False.elim (exclude hc q g e i a u w)
  by_cases b : y<x
  · exact False.elim (exclude hc q g e j b w u)
  grind

theorem Data.globalUnique (h : Data a c b v A C B f) (hc : CompleteUnit R)
    (i : 0<x) (j : 0<y) (u : ∀ t,0<t → f x≤f t) (w : ∀ t,0<t → f y≤f t) : x=y := by
  have localize (x : R) (l : 0<x) (e : ∀ t,0<t → f x≤f t) : Prism.LocalMinimum f x := by
    obtain ⟨d,t,v,_⟩ := smaller l l
    exact ⟨d,x+1,v,by grind,fun y _ j _=>e y (lt_of_lt_of_le t j)⟩
  exact h.localUnique hc i j (localize _ i u) (localize _ j w)

def contact (m : Nat→R→R) (u : R) : Nat→R→R
  | 0 => fun x=>m 0 x-u
  | i+1 => m (i+1)

theorem contactLadder (lad : ∀ n,Ladder m n) (u : R) (n : Nat) :
    Ladder (contact m u) n := by
  intro i hi
  cases i with
  | zero =>
    exact ((lad 1 0 (by omega)).sub (Der.const u)).eq (fun x=>by rw [contact];grind)
  | succ i => exact lad n _ hi

theorem Data.level (h : Data a c b v A C B f) (hc : CompleteUnit R)
    (lad : ∀ n,Ladder m n) (eq : ∀ x,0<x → f x=m 0 x)
    (r : Roots (contact m u) n t l) : n≤3 := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases a : 0<n
    · obtain ⟨y,z,_⟩ := descend r ((contactLadder lad u _).rolle hc t) a
      have i := h.count hc lad eq (l:=y) (n:=n) (t:=t) z
      omega
    omega

#print axioms Data.count
#print axioms Data.localUnique
#print axioms Data.globalUnique
#print axioms Data.level
end Variation
