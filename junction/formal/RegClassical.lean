import RegSided
import VolJump
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open Short.Taylor
theorem sidedD (p : D f g) (L : R) : Sided L f := by
  intro x hx
  refine ⟨f x,f x,?_⟩
  intro e he
  obtain ⟨s,K,l,k,q⟩ := localBound p hx.1
  obtain ⟨a,ha,d⟩ := splitTol he k
  obtain ⟨δ,b,i,j⟩ := smaller l ha
  refine ⟨δ,b,?_⟩
  intro t ht u v
  have := q δ (le_of_lt b) i t ht.1 (by grind) (by grind)
  have := mul_le_mul_of_nonneg_left (le_of_lt j) (le_of_lt k)
  grind

theorem regD (p : D f g) (hc : CompleteUnit R) (hl : 0 ≤ L) : Reg L f := by
  obtain ⟨a,b,q⟩ := Vol.bounded hc p hl
  have := sq_nonneg (a:=a+1)
  have := sq_nonneg (a:=b-1)
  have := sq_nonneg (a:=a)
  have := sq_nonneg (a:=b)
  apply (sidedD p L).reg hc hl (K:=2+a^2+b^2) (by grind)
  intro x hx
  have := q x hx
  grind

theorem prD (p : D f g) (hc : CompleteUnit R) (hl : 0 ≤ L) (v : D h u)
    (eq : ∀ x, Inside L x → g x=h x) : Pr L f h := by
  have t := ftc hc (f:=h) ⟨_,v⟩
  refine ⟨regD v hc hl,?_⟩
  intro x hx
  exact sameD hc p ((D.const (f 0)).add t.2) (by rw [t.1]; grind)
    (fun y hy => by rw [eq y hy]; grind) x hx

theorem traceEdge (p : Trace (fun _ => 1) L r f g) (hc : CompleteUnit R) (hl : 0 ≤ L) :
    Edge (fun _ => 1) L r 0 f g := by
  obtain ⟨P,d,l⟩ := p.second
  have w := scaled r p.first
  refine ⟨hc,prD p.first hc hl d (fun _ _ => rfl),_,prD d hc hl w ?_,?_⟩
  · intro t ht; rw [l t ht]; unfold scale; grind
  intro t _
  unfold scale
  grind

#print axioms traceEdge

end Short.RI
