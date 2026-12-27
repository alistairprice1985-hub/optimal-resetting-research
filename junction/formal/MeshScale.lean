import MeshGrid
import ArborBudget
import BridgeSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K) {A : R} {k : Nat}
theorem dyadic (gap : 1≤A^2*p.poles 0) (i : 0<b) (j : b≤L) (l : b≤2^k) :
    ∃ n : Nat, n≤k+1 ∧ ∀ P : Nat, 0<P → p.Grid A P 0 b (n*P) := by
  induction k generalizing b with
  | zero =>
    rw [Semiring.pow_zero] at l
    refine ⟨1,by omega,?_⟩
    intro P h
    rw [Nat.one_mul]
    exact p.singleGrid (le_refl _) i j h (Or.inl (by grind))
  | succ k ih =>
    by_cases m : b≤2^k
    · obtain ⟨n,t,u⟩ := ih i j m
      exact ⟨n,by omega,u⟩
    have pos := power_pos (show (0:R)<2 by grind) k
    obtain ⟨n,t,u⟩ := ih pos (by grind) (le_refl _)
    refine ⟨n+1,by omega,?_⟩
    intro P h
    rw [Nat.succ_mul]
    apply p.joinGrid (u P h)
    apply p.singleGrid (le_of_lt pos) (by grind) j h
    rw [Semiring.pow_succ] at l
    have z := p.tailArea gap (le_of_lt pos) (by grind)
    have q := (p.run ⟨le_of_lt i,j⟩ (endpoint (le_of_lt p.len)) j).1
    have c : p.densityMass (2^k) b≤p.densityMass (2^k) L := by
      unfold densityMass
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos_iff.mpr p.bound))
      grind
    exact Or.inr ⟨by grind,le_trans (mul_le_mul_of_nonneg_left c (le_of_lt pos)) z⟩

theorem physicalCap (gap : 1≤A^2*p.poles 0) : L^2≤4*A^2*K := by
  obtain ⟨v⟩ := Bridge.metric p.complete
  letI : Bridge.Euclidean R := v
  obtain ⟨t,h,e⟩ := Bridge.quarter p.len
  let x := 2*t
  have b : 0≤x := by unfold x; grind
  have j : x<L := by unfold x; grind
  have u : x+x=L := by unfold x; grind
  have z := p.tailArea gap b j
  have a := (p.run ⟨b,le_of_lt j⟩ (endpoint (le_of_lt p.len)) (le_of_lt j)).1
  have m := mul_le_mul_of_nonneg_left z (le_of_lt p.bound)
  rw [show K*(x*p.densityMass x L)=x*(K*p.densityMass x L) by grind,p.massScale] at m
  have n := mul_le_mul_of_nonneg_left a b
  have o := le_trans n m
  rw [←u] at o ⊢
  grind

theorem capBound (gap : 1≤(12800:R)^2*p.poles 0) (l : Arbor.Allowed L K k) :
    L≤2^(k+15) := by
  rcases l with v|v
  · exact le_trans v (High.pow_mono (by grind) (by omega))
  have z := p.physicalCap gap
  apply Bridge.sq_le (le_of_lt (power_pos (by grind) _))
  rw [Semiring.pow_add,show (2:R)^15=32768 by grind]
  have := sq_nonneg (a:=(2:R)^k)
  grind

theorem cover (gap : 1≤(12800:R)^2*p.poles 0) (l : Arbor.Allowed L K k) :
    ∃ n : Nat, n≤k+16 ∧ ∀ P : Nat, 0<P → p.Grid 12800 P 0 L (n*P) :=
  p.dyadic gap p.len (le_refl _) (p.capBound gap l)

#print axioms cover
end Segment

end Short.RI
