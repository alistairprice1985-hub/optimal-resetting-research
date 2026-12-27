import CondenseBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω ν ψ β : Nat → R} {s K M δ x y a b X Y : R} {U V : R → YLow.Jet R}
  {A B D G Q P₀ S₀ V₀ W₀ : Map R} {n i j N k : Nat} {m F : Table R} {u z : C R}
open Backdrop
theorem foldedSize {z w : C R} (i : mag z≤2^(10*N)*a)
    (j : mag w≤2^3*(2^(10*N)*b)*Y) (an : 0≤a) :
    mag (z+w)≤2^(10*N+3)*(a+b*Y) := by
  have y := mul_nonneg (High.pow_nn (show (0:R)≤2 by grind) (10*N)) an
  rw [Semiring.pow_add]
  exact le_trans (magAdd _ _) (by grind)

theorem findRoots (hc : CompleteUnit R) (hp : 0<δ) (v : Pool ν ψ s K V)
    (t : Cloud δ N B b) (r : ∀ x,0≤x → x≤64*δ → (B (real (-x))).im=0)
    (l : B (real (32*δ))=real y) (bp : 0<b) (by' : b≤y)
    (sm : ∀ i,i<k → ν i≤64*δ) :
    ∃ j β, j≤N ∧ (∀ i,i<j → 0<β i) ∧
      ((∀ i,i<k → 0≤Tower.product β δ j (-(ν i))*(B (real (-(ν i)))).re) ∨
       (∀ i,i<k → Tower.product β δ j (-(ν i))*(B (real (-(ν i)))).re≤0)) := by
  obtain ⟨j,β,d,_,g,o⟩ := Prism.signs (N:=N) hc hp t.germ r
    (fun i h => ⟨v.pos i,sm i h⟩) (fun i j ij _ => v.mono i j (by omega))
    l (lt_of_lt_of_le bp by') (fun z h => le_trans (t.size z h)
      (mul_le_mul_of_nonneg_left by' (High.pow_nn (by grind) N)))
  exact ⟨j,β,d,fun i h => (g i h).1,o⟩
#print axioms findRoots
end Prism.Horizon
