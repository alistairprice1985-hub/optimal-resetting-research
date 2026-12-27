import FixedLocate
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



/-- Balanced mass. A common level at or below the zero-rate mean
allows a lower frequency anchor. All positive stationary orders count. -/
theorem smallBalanced (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (a1 : 64*d*I w₁ d≤b*c*I w₂ e) (a2 : 64*c*e*I w₂ e≤b*c*I w₁ d)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (level : ∀ i,i<n → g.meanTable hc 0 (τ i)=L)
    (low : L≤I (I w₀) 1+I w₁ d+c*I w₂ e) :
    b*c*(n:R)^4≤10^25*((I w₁ d+c*I w₂ e)*d*e) := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Euclidean R := metric
  have m₁ : 0<I w₁ d := (show Short.RI.Segment w₁ d K from
    ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩).massPositive
  have m₂ : 0<I w₂ e := (show Short.RI.Segment w₂ e K from
    ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩).massPositive
  have y := mul_pos g.lengths.2.1 m₂
  let M := I w₁ d+c*I w₂ e
  have mp : 0<M := by unfold M; grind
  have cost := mul_pos (mul_pos mp xd) xe
  by_cases hn : n=0
  · rw [hn,Semiring.natCast_zero]
    unfold M at cost
    grind
  have hp : 0<8*M*d*e := by grind
  have p : 0<b*c := by grind
  let s := b*c*(8*M*d*e)⁻¹
  have sp : 0<s := mul_pos p (inv_pos_iff.mpr hp)
  have scale : 8*s*M*d*e=b*c := by
    have a : s*(8*M*d*e)=b*c := by
      unfold s
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
    grind
  obtain ⟨edge,pos,floor,pay⟩ :=
    locate hc g xd xe dsmall esmall a1 a2 roots level low sp scale (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  have hk := g.bound
  obtain ⟨r,Z,_,G,hr,_,eq,ze,hz,ub,_,v,list⟩ := choose hc hk model roots
  have sr := le_trans (edge 0 (by omega)) (list.range 0 (by omega)).2
  exact pairedCount hc hk model hr eq (by grind) ze ub v sp sr scale (le_of_lt cost)
    list edge level pos floor pay

#print axioms smallBalanced

end Horizon
end Prism
