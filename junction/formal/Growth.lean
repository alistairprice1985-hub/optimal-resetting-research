import GrowthCost
import GrowthSupply
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

/-- All interpolation scales are available before the nodes and perturbations are
    specified. The bound on H pays for the cubic term in Window. -/
theorem Growth.plan (exp : Switch.BM.Exponential E)
    (dim : 2≤n) (low : 1≤H) (hi : H^3≤(n:R))
    (span : E (H/4)≤(n:R)) (bp : 0<b) (sm : 2*b≤1)
    (capacity : 10^76*(n:R)^4≤K*b^2*H^2) :
    ∃ s D d t h B L, Growth n H s D d t h B ∧ 2*s=H/4 ∧
      (b⁻¹)^2*(1024*B)≤K ∧ 1≤B ∧ 4≤B*(E (-2*s))^2 ∧ 80≤B*d^2 ∧ 32*d≤1 ∧
      1≤L ∧ 1+24*B^2/b≤L^2 ∧ 10000*(n:R)≤d*L ∧ 2≤d*L ∧
      (∀ y, Optical.Taper.patch y → band d n y) ∧
      (∀ δ : R, 0≤δ → 4*δ*(n:R)≤1 → Window (band d n) δ n D d t h) ∧
      (∀ α : R, 1≤12*α → α≤2 → ∃ ε e, Supply n s d t α ε e) := by
  obtain ⟨s,D,d,t,h,B,w⟩ := Growth.make dim low hi
  have spanEq : 2*s=H/4 := by
    rw [Field.div_eq_mul_inv,←w.span,show 8*s=2*s*4 by grind,
      Semiring.mul_assoc,Field.mul_inv_cancel (show (4:R)≠0 by grind),Semiring.mul_one]
  obtain ⟨L,_,j,m,q,g⟩ := w.limit bp sm
  obtain ⟨u,a,p,o⟩ := w.fit exp (by rw [spanEq]; exact span)
  exact ⟨s,D,d,t,h,B,L,w,spanEq,w.transfer bp capacity,u,a,p,o,j,m,q,g,
    fun _ v => w.patch v,fun _ x y => w.window x y,fun _ x y => w.supply x y⟩

#print axioms Growth.plan
end Optical.Taper
