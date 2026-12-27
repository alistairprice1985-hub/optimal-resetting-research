import FixedRoots
import FixedBalanced
import FixedBase
import FixedPair
import JunctionLinkZero
import FixedAssemble
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}



open JunctionLink
variable {f : R → R} {l : List R} {W : R}

/-- Quantitative upper bound with multiplicities for positive stationary
points all at one level below or equal to the zero-rate mean. -/
theorem fixedMass (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (level : ∀ i,i<n → g.meanTable hc 0 (τ i)=L)
    (low : L≤I (I w₀) 1+I w₁ d+c*I w₂ e) :
    b*c*(n:R)^4≤10^40*(b*c+(I w₁ d+c*I w₂ e)*d*e) :=
  smallMass hc g xd xe dsmall esmall roots
    (fun a1 a2 => smallBalanced hc g xd xe dsmall esmall a1 a2 roots level low)

/-- Every finite list of distinct global minimizers, in arbitrary order.
The bound also applies if zero is one of the minimizing rates. -/
theorem fixedGlobal (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (du : d≤W) (eu : e≤W) (sol : Result g hc f)
    (h : l.Nodup) (opt : ∀ x,x∈l → Global f x) :
    b*c*((l.length-1:Nat):R)^4≤10^41*(b*c+K*W*d*e) := by
  obtain ⟨s,p,o⟩ := sortRates h
  rw [←p.length_eq]
  cases s with
  | nil =>
    have cap := g.bound
    have v := mul_pos (mul_pos (mul_pos (show 0<K by grind) (lt_of_lt_of_le xd du)) xd) xe
    rw [List.length_nil,show (0:Nat)-1=0 by omega,Semiring.natCast_zero]
    grind
  | cons x xs =>
    let τ := fun i => if e : i<(x::xs).length then (x::xs)[i] else 0
    have v (i : Nat) (hi : i<(x::xs).length) : τ i=(x::xs)[i] := dif_pos hi
    have u (i : Nat) (hi : i≤xs.length) : Global f (τ i) :=
      opt _ (p.mem_iff.mp (List.mem_of_getElem (v _ (by rw [List.length_cons]; omega)).symm))
    have r (i j : Nat) (a : i<j) (b : j≤xs.length) : τ i<τ j := by
      rw [v i (by rw [List.length_cons];omega),v j (by rw [List.length_cons];omega)]
      exact List.pairwise_iff_getElem.mp o _ _ _ _ a
    obtain ⟨roots,q,low⟩ := equalRoots hc g sol u r
    rw [List.length_cons,show xs.length+1-1=xs.length by omega]
    exact smallIdeal hc g xd xe dsmall esmall roots
      (fun a1 a2 => smallBalanced hc g xd xe dsmall esmall a1 a2 roots q low) du eu

#print axioms fixedMass
#print axioms fixedGlobal

end Horizon
end Prism
