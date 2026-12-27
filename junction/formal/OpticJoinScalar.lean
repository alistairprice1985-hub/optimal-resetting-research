import OpticJoinGrid
import LatticeContinuous
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y z w r h l L B X K D ε γ : R}
variable {n k j i m N : Nat} {p q : Nat → R} {E : R → R} {u v U V : C R}
variable {G : Grid E n z d s L ε}
theorem Family.scalar (F : Family G D X B K) (hc : CompleteUnit R) (hr : 0≤r)
    (l : 1≤x) (eq : r*B=x^2-1) :
    Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p=>F.Y p r) := by
  have h (i : Nat) : Brouwer.Scalar (2*n) (Deck (2*n) (64*z))
      (fun p=>synth G.a (mask d p) (2*n+1) i) :=
    Lattice.continuous (P:=fun p=>mask d p) G.a
      (fun j _=>maskContinuous (2*n) (64*z) d j) i
  exact installedContinuous (P:=fun p=>synth G.a (mask d p) (2*n+1)) hc h
    (fun p hp=>⟨F.js p,F.installed p hp,F.solver p hp,F.Yeq hp r⟩)
    hr G.setup.exp rfl (le_of_lt G.step) l eq G.inv
#print axioms Family.scalar
end Optical.Join
