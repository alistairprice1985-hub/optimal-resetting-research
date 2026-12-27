import MeshGrid
import MeshMax
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Cells
open Count Bridge
variable {μ ν : Nat → R} {m y : Mesh R} {A : R} {P n j k b : Nat}

structure Layout (m : Mesh R) (A : R) (P : Nat) (μ : Nat → R) (n j : Nat) : Prop where
  cover : ∀ i, i<j → BlockCell (m.len i) (m.mass i) A P
  eval : ∀ i, i<j → Linear (m.eval i)
  gram : ∀ x, partialSum (m.weightedMass x) j=normVec x n ∧
    partialSum (m.kinetic x) j=partialSum (fun i => μ i*(x i)^2) n
  test : ∀ x, ∀ i, i<j → ∃ y,
    m.weightedMass x i ≤ m.mass i*y^2 ∧
    ∀ a b, 0≤a^2*m.kinetic x i-2*a*b*(y-m.eval i x)+b^2*m.len i

theorem Layout.orthogonal (h : Layout m A P μ n j) :
    Orthogonal m μ n j :=
  ⟨h.eval,fun _ _ => h.gram _,fun _ _ => h.test _⟩
end Cells

namespace Segment
open Cells
variable (p : Segment w L K) {A : R} {P n j : Nat}
noncomputable def physicalMesh (n : Nat) (s : R) (a b : Nat → R) : Count.Mesh R where
  len := fun i => b i-a i
  mass := fun i => p.densityMass (a i) (b i)
  eval := fun i v => s*(p.position v n).val (a i)
  kinetic := fun v i => dot (fun _ => K) (a i) (b i) (p.velocity v n) (p.velocity v n)
  weightedMass := fun v i => dot w (a i) (b i) (p.position v n) (p.position v n)

theorem layout (h : p.Grid A P 0 L j) (n : Nat) :
    ∃ m, Layout m A P p.poles n j := by
  obtain ⟨a,b,c,t⟩ := h
  obtain ⟨s,_,sq⟩ := DiskProof.positiveRoot p.complete p.bound
  refine ⟨p.physicalMesh n s a b,fun _ i => (c _ i).2.2.2,fun _ _ => p.positionLinear _ _ _,?_,?_⟩
  · intro v
    constructor
    · change partialSum (fun i => dot w (a i) (b i) (p.position v n) (p.position v n)) j=_
      unfold dot
      rw [t (J w _ _),p.gramMass,jzero p.complete p.speed.variation (le_of_lt p.len)]
      grind
    change partialSum (fun i => dot (fun _ => K) (a i) (b i)
      (p.velocity v n) (p.velocity v n)) j=_
    unfold dot
    rw [t (J (fun _ => K) _ _),p.gramSpeed,jzero p.complete (regularC K) (le_of_lt p.len)]
    grind
  intro v i h
  obtain ⟨o,l,u,_⟩ := c _ h
  exact p.cellTest (p.positionD v n) sq o l u

#print axioms layout
end Segment

end Short.RI
