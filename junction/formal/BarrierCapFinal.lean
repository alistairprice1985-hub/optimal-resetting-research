import BarrierCapZeros
import BarrierCapSweep
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {l : Nat→R}
theorem spread (hc : CompleteUnit R) (o : Listed f M (1+ε) n l)
    (p : Heat f M m) (mp : 0<M) (h : 0<ε) (u : ε≤1)
    (progress : 14<2^(k+1)*ε) : Wide l n (k+1) := by
  intro i j hi
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,v,w,t⟩ := o.gaps (i+k) hi
  have z := o.zeros p j (show i+k<n by omega) v
  have x : 0<l i := (z.range 0 (by omega)).1
  have xy : l i≤y := (z.range 0 (by omega)).2
  have a : 4*y≤5*l i := by
    change ¬5*l i<4*l (i+k+1) at bad
    grind
  have s : 0<3*l i-2*y := by grind
  have r := sweep hc p.major z (s:=3*l i) (le_refl _) s y (le_refl _) s 1 (Or.inl rfl)
  rw [Semiring.mul_one] at r
  have end₀ := p.limit mp h u x xy a (o.contacts _ (by omega)).2 t r
  grind (ematch := 0)

open Arbor
/-- Power budgets for both logarithms. The knot count is independent of
the two reflecting lengths except through the truncated minimum L. -/
theorem smallBarriers (hc : CompleteUnit R) (med : Medium w₀ w₁ w₂ b c d e K)
    (pd : 0<d) (pe : 0<e) (sel : L=1 ∨ L=d ∨ L=e)
    (obj : ∀ r,0<r → Short.RI.Mean w₀ w₁ w₂ b c d e r (f r))
    (o : Listed f M (1+ε) n l) (ep : 0<ε) (u : ε≤1)
    (left : 1≤2^k*ε) (right : K*L^2≤2^j*ε) :
    n≤2+4*(j+22)*(k+4) := by
  by_cases z : n≤2
  · omega
  obtain ⟨mp,m,y⟩ := heated hc med obj o (by omega)
  have w : 14 < 2^(k+3+1)*ε := by rw [show k+3+1=k+4 by omega,Semiring.pow_add];grind
  have r : Wide l n (k+4) := spread hc o y mp ep u w
  have l : 0<L := by grind
  have k := med.bound
  have t : 0<K*L^2 := mul_pos (by grind) (by have := mul_pos l l;grind)
  exact o.windows (o.spacing hc med pd pe sel obj ep u (le_refl _)) r t ep right
#print axioms smallBarriers
#print axioms robust
end BarrierCap
