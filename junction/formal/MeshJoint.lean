import MeshSingle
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
variable {μ ν : Nat → R} {m M : Mesh R} {A : R} {P n j k b : Nat}
def skipVec (n : Nat) (x : Vec R) := fun i => x (n+i)
def beside (m M : Mesh R) (j n : Nat) : Mesh R where
  len := Bridge.join j m.len M.len
  mass := Bridge.join j m.mass M.mass
  eval := fun i x => if i<j then m.eval i x else M.eval (i-j) (skipVec n x)
  kinetic := fun x => Bridge.join j (m.kinetic x) (M.kinetic (skipVec n x))
  weightedMass := fun x => Bridge.join j (m.weightedMass x) (M.weightedMass (skipVec n x))

theorem splitSum (f : Nat → R) (n k : Nat) :
    partialSum f (n+k)=partialSum f n+partialSum (fun i => f (n+i)) k := by
  induction k with
  | zero => simp only [partialSum]; grind
  | succ k ih =>
    rw [show n+(k+1)=n+k+1 by omega,partialSum,ih,
       show partialSum (fun i => f (n+i)) (k+1)=partialSum (fun i => f (n+i)) k+f (n+k) from rfl]
    grind

theorem splitEnergy (μ ν : Nat → R) (v : Vec R) (n k : Nat) :
    partialSum (fun i => Bridge.join n μ ν i*(v i)^2) (n+k) =
    partialSum (fun i => μ i*(v i)^2) n+partialSum (fun i => ν i*(skipVec n v i)^2) k := by
  rw [←concatenate]
  have eq : (fun i => Bridge.join n μ ν i*(v i)^2)=Bridge.join n
        (fun i => μ i*(v i)^2) (fun i => ν i*(skipVec n v i)^2) := by
    funext i
    unfold Bridge.join skipVec
    split
    · rfl
    dsimp only
    rw [show n+(i-n)=i by omega]
  rw [eq]

theorem Layout.joined (a : Layout m A P μ n j) (b' : Layout M A P ν k b) :
    Layout (beside m M j n) A P (Bridge.join n μ ν) (n+k) (j+b) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i h
    by_cases l : i<j
    · simp only [beside,Bridge.join,if_pos l]
      exact a.cover _ l
    simp only [beside,Bridge.join,if_neg l]
    exact b'.cover _ (by omega)
  · intro i h x y c d
    by_cases l : i<j
    · simp only [beside,if_pos l]
      exact a.eval _ l _ _ _ _
    simp only [beside,if_neg l]
    exact b'.eval (i-j) (by omega) (skipVec n x) (skipVec n y) c d
  · intro v
    simp only [beside,concatenate,(a.gram v).1,(a.gram v).2,
      (b'.gram (skipVec n v)).1,(b'.gram (skipVec n v)).2]
    constructor
    · unfold normVec skipVec
      exact (splitSum (fun i => (v i)^2) n k).symm
    exact (splitEnergy μ ν v n k).symm
  intro v i h
  by_cases l : i<j
  · simp only [beside,Bridge.join,if_pos l]
    exact a.test v i l
  simp only [beside,Bridge.join,if_neg l]
  exact b'.test (skipVec n v) (i-j) (by omega)

#print axioms Layout.joined
end Cells

end Short.RI
