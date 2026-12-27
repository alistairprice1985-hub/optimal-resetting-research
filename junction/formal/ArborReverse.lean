import ArborForward
import RegTree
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

def rev (L : R) (F : R → R) := fun t => F (L-t)

theorem regRev (p : Reg L f) : Reg L (rev L f) := by
  intro e he
  obtain ⟨F,k⟩ := p e he
  refine ⟨fun x => -F (L-x),?_,?_⟩
  · intro x y a b c
    have := k.inc (L-y) (L-x) (by grind) (by grind) (by grind)
    grind
  intro x y a b c
  have := k.diff (L-y) (L-x) (by grind) (by grind) (by grind)
  unfold rev
  grind

theorem reflected (p : Pr L F f) (hc : CompleteUnit R) (i : Inside L x) :
    F L-F (L-x)=I (rev L f) x := by
  obtain ⟨l,r⟩ := i
  have v := regRev p.ok
  have z := v.zero hc (le_trans l r)
  let J := I (rev L f)
  let D := fun t => F L-F (L-t)-J t
  have h (e : R) (pe : 0<e) :
      D x≤0+e*(2*x+1) ∧ 0≤D x+e*(2*x+1) := by
    obtain ⟨A,g⟩ := v e pe
    let H := fun t => 2*A t
    have k (a b : R) (u : 0≤a) (w : a≤b) (t : b≤x) :
        -((b-a)*(H b-H a+2*e)) ≤ D b-D a ∧ D b-D a ≤ (b-a)*(H b-H a+2*e) := by
      let B := A b-A a+e
      have y := p.increment hc (show 0≤L-b by grind) (show L-b≤L-a by grind)
        (show L-a≤L by grind) (x:=rev L f a-B) (y:=rev L f a+B) (by
          intro i li ij
          have t1 := g.diff a (L-i) u (by grind) (by grind)
          have t2 := g.inc (L-i) b (by grind) (by grind) (by grind)
          unfold rev at t1 ⊢
          rw [show L-(L-i)=i by grind] at t1
          unfold B; grind)
      have := g.error v hc u w (le_trans t r)
      unfold H D J B at *
      grind
    have m : ∀ a b, 0≤a → a≤b → b≤x → H a≤H b := by
      intro a b i j t
      have := g.inc a b i j (le_trans t r)
      unfold H
      grind
    have a := patchVariation (g:=fun t => D t+2*e*t) hc l m (by
      intro a b i j t; have := k a b i j t; grind)
    have b := patchVariation (g:=fun t => -D t+2*e*t) hc l m (by
      intro a b i j t; have := k a b i j t; grind)
    have j : D 0=0 := by unfold D J; rw [z]; grind
    clear k m
    grind
  have y : 0<2*x+1 := by grind
  have u := le_antisymm (tight y (fun e j => (h e j).1)) (tight y (fun e j => (h e j).2))
  unfold D J at u
  grind

theorem primitiveRev (p : Pr L F f) (hc : CompleteUnit R) :
    Pr L (rev L F) (fun x => -rev L f x) := by
  rw [show (fun x => -rev L f x)=(fun x => -1*rev L f x) by funext x; grind]
  have y := regRev p.ok
  refine ⟨y.scale _,?_⟩
  intro x ix
  rw [y.scaleI hc _ ix,←reflected p hc ix]
  unfold rev
  grind

#print axioms primitiveRev

end Arbor
