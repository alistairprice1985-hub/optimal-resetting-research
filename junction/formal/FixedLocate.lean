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



theorem locate (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (xd : 0<d) (xe : 0<e) (dsmall : 64*d≤b*c) (esmall : 64*e≤b*c)
    (a1 : 64*d*I w₁ d≤b*c*I w₂ e) (a2 : 64*c*e*I w₂ e≤b*c*I w₁ d)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ)
    (level : ∀ i,i<n → g.meanTable hc 0 (τ i)=L)
    (low : L≤I (I w₀) 1+I w₁ d+c*I w₂ e)
    (sp : 0<s) (scale : 8*s*(I w₁ d+c*I w₂ e)*d*e=b*c) (hn : 0<n) :
    (∀ i,i<n → s≤τ i) ∧ L<g.meanTable hc 0 s ∧ I (I w₀) 1≤L ∧
    4*(L-I (I w₀) 1)≤g.meanTable hc 0 s-I (I w₀) 1 := by
  have p := JunctionLink.canonical hc g
  have sol := fun r hr => (p.spatial r hr _).mpr rfl
  obtain ⟨ex,pay,cost⟩ := balanced hc g xd xe dsmall esmall a1 a2 sp scale sol
  rw [p.positive _ sp] at pay
  have edge (i : Nat) (hi : i<n) : s≤τ i := by
    have x := (roots.range i hi).1
    by_cases a : τ i≤s
    · have v := ex (τ i) x a
      rw [p.positive _ x,level i hi] at v
      grind
    grind
  have eq := ex s sp (le_refl _)
  rw [p.positive _ sp] at eq
  refine ⟨edge,by grind,?_,by grind⟩
  have h := (roots.range 0 hn).1
  obtain ⟨x,y,i,j,_,_,l⟩ := Fixed.floorMean hc g ⟨hc,xd,g.floor.2.1,g.ceiling.2.1⟩
    ⟨hc,xe,g.floor.2.2,g.ceiling.2.2⟩ h (sol _ (le_of_lt h))
  rw [p.positive _ h,level 0 hn] at l
  have cy := mul_pos g.lengths.2.1 j
  have z := mul_pos (mul_pos (mul_pos h (show 0<b*c by grind)) i) j
  grind

#print axioms locate

end Horizon
end Prism
