import HorizonFocus
import PrismCases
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
variable [Euclidean R] {f : Map R} {q : Model R}

theorem choose (hc : CompleteUnit R) (hk : 1≤K)
    (model : Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)
    (roots : Roots (Stationary F) n t τ) :
    ∃ (r Z s : R) (G : Plane R),0<r ∧ 1≤K*r ∧ 2*(φ₁ r+φ₂ r)=3 ∧ Z^2=K*r ∧ 1≤Z ∧
      Z^2≤384*K ∧ 1024000*s=1 ∧ Focus F n K Z r G ∧ Roots (Stationary F) n r τ := by
  have k : 0<K := by grind
  obtain ⟨r,p,l,h,e,high⟩ := model.high hc hk
  have q : K*r ≤ (K*r)^2 := by
    have := mul_le_mul_of_nonneg_left l (show 0 ≤ K*r by grind)
    grind
  obtain ⟨Z,hz,_,eq⟩ := Count.root_interval hc (a:=(1:R)) zero_lt_one l (by grind) q
  have ub : Z^2 ≤ 384*K := by
    have := mul_le_mul_of_nonneg_left h (le_of_lt k)
    grind
  have rates : Roots (Stationary F) n r τ := by
    refine ⟨?_,roots.mono,roots.vanish⟩
    intro i hi
    refine ⟨(roots.range i hi).1,?_⟩
    have val := roots.zero hi
    change F 1 (τ i) = 0 at val
    by_cases g : r ≤ τ i
    · have w : 0 < -(F 1 (τ i)) := (high _ g).2.2
      rw [val] at w
      grind
    grind
  obtain ⟨pm,sl,_⟩ := high r (le_refl _)
  have u : (1024000:R)*(1024000:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
  obtain ⟨i,big,_⟩ := stepCount hc (zero_lt_one (R:=R)) k
  have cap : K≤((2:R)^i)^2 := by
    have := powLinear (R:=R) i
    have := Count.product zero_le_one (show 0≤K by grind)
      (show (1:R)≤2^i by grind) (show K≤2^i by grind)
    grind
  obtain ⟨x,a,_⟩ := model.behind.select hc hk p n (k:=i) (Or.inr cap) u
  obtain ⟨y,b,_⟩ := model.other.select hc hk p n (k:=i) (Or.inr cap) u
  obtain ⟨q,_,_,ref,raw,v⟩ := road model hc k p e a b
  rw [←eq] at ref raw
  obtain ⟨G,g⟩ := focus hc k p (by grind) eq model.solution.2 raw ref v pm sl
  exact ⟨r,Z,_,G,p,l,e,eq,hz,ub,u,g,rates⟩

#print axioms choose

end Horizon
end Prism
