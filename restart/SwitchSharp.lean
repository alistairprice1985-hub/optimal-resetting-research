import SwitchMinimum
import SwitchReversible
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open FirstStep Transient Degree FiniteChain

def Example (cs : List R) (z : Bool) (F : Matrix R) (is : List Nat) (p : Nat → R) :=
  is.Nodup ∧ normalized (fun i _ => p i) is ∧
  Physical (Transient.fixed F) is (fun i _ => p i) 0 ∧
  Wins (withDelay (Transient.fixed F) is (fun i _ => p i) 0) z cs

/-- Exact state complexity. The minimum runs over arbitrary finite transient
chains. Two constructions attain it, one with deterministic launch, one
with a reversible path, killing at the end and positive launch everywhere. -/
theorem sharp (hc : CompleteUnit R) (cs : List R)
    (pos : ∀ c∈cs, 0<c) (ne : 0<cs.length) (z : Bool) :
    let N := 2*cs.length+1+z.toNat
    (∀ (F : Matrix R) is p, Example cs z F is p → N ≤ is.length) ∧
    (∃ (F : Matrix R) (p : Nat → R), (Path.ks N).length=N ∧
       Example cs z F (Path.ks N) p ∧ Path.ReversiblePath N F ∧ ∀ i, i<N → 0<p i) ∧
    (∃ (F : Matrix R) (is : List Nat), is.length=N ∧ 0∈is ∧
       Example cs z F is (point R · 0) ∧ ∀ i∈is, 0<act is F (fun _ => 1) i) := by
  obtain ⟨F,p,l,d,v,m,n,w,q⟩ := Path.inversePath hc z cs pos
  obtain ⟨A,is,a,nd,u,k,h,b,j⟩ := inverseFinite hc z cs pos
  refine ⟨?_,⟨F,p,l,⟨d,n,w,q⟩,v,m⟩,⟨A,is,a,u,⟨nd,k,h,j⟩,b⟩⟩
  rintro Z xs p ⟨e,f,g,h⟩
  exact minimum hc z cs pos ne Z xs p e f g h

#print axioms sharp
#print axioms Path.pathEvents
#print axioms designedEvents
#print axioms Switch.eventSwitches
end Switch.Design
