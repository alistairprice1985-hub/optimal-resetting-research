import LatticeBound
import LatticeCoarse
import LatticeTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

/-- Uniform Wiener estimate and a certified truncation error for
    T((a-z)/(1-az)), valid on the open disk. -/
theorem synthesis (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ) :
    (∀ N,cost (synth a p m) N≤17*γ) ∧
      (∀ z : C R,mag z<1 → ∀ N,
        mag (valP p m (phi a (real 0-z))-valP (synth a p m) N z) ≤ 17*γ*(mag z)^N) := by
  refine ⟨wiener c g,?_⟩
  intro z i N
  have l : norm a<1 := by rw [normPos c.range.1];exact c.range.2.1
  obtain ⟨t,y,b⟩ := coarse l (le_of_lt i) p m
  exact tighten hc i (wiener c g) y b N

theorem coefficients (hc : CompleteUnit R) (hn : 0<n) (hh : 0<h)
    (u : h*(n:R)≤1) (v : (1+h)*a=1-h) (i : 0<γ) (l : m≤2*n+1)
    (j : stop m p) (e : (n:R)*partialSum (fun k => (p k)^2) m≤γ^2)
    (d : (n:R)^3*partialSum (fun k => (p (k+1)-p k)^2) m≤γ^2) :
    ∃ f : Nat → R,norm (f 0)≤2*γ ∧ (∀ N,cost (drop f) N≤15*γ) ∧
      (∀ N,cost f N≤17*γ) ∧
      (∀ z : C R,mag z<1 → ∀ N,mag (valP p m (phi a (real 0-z))-valP f N z) ≤ 17*γ*(mag z)^N) := by
  have c : Clock a h n := ⟨hn,hh,u,v⟩
  have g : Size p m n γ := ⟨i,l,j,e,d⟩
  exact ⟨synth a p m,originBound c g,tailBound c g,synthesis hc c g⟩

#print axioms synthesis
#print axioms coefficients

end Optical.Lattice
