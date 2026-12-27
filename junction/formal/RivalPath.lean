import PrismEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism.JunctionLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r t s u v A B K D L M X Y α β : R}
variable {F G f g ρ w w₀ w₁ w₂ : R → R}

namespace Rival

theorem energyDrop (j : 0≤x) (i : x≤1) (s : 0≤t) (h : t≤1) :
    (2-x)^4*(2*u*v+2*t*u*v)-4*(2-x)^3*(u^2+v^2)≤0 := by
  have n : 0≤u^2+v^2 := by have := sq_nonneg (a:=u); have := sq_nonneg (a:=v); grind
  have m := mul_nonneg (show 0≤1+t by grind) (sq_nonneg (a:=u-v))
  have a := mul_nonneg (show 0≤1-t by grind) n
  have b : 2*u*v+2*t*u*v≤2*(u^2+v^2) := by grind
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg (a:=(2-x)^2))
  have k := mul_nonneg (show 0≤2-x by grind) (sq_nonneg (a:=2-x))
  have l := mul_nonneg (mul_nonneg j k) n
  grind

/-- Unit path growth for 0≤r≤1. The integrating factor (2-x)^4
    controls the sum of the squared solution and squared slope. -/
theorem path (hc : CompleteUnit R) (p : Hom L r ρ F f)
    (l : 0≤L) (h : L≤1) (a : 0≤r) (j : r≤1)
    (unit : ∀ x,Inside L x → ρ x=1) :
    (F L)^2+(f L)^2≤16*((F 0)^2+(f 0)^2) := by
  have A := (p.value.product p.value hc).plus (p.deriv.product p.deriv hc) hc
  have B := Pr.affine hc L 2 (-1)
  have C := B.product B hc
  have D := C.product C hc
  have y := up (D.product A hc) hc (le_refl _) l (le_refl _) (a:=0) (by
    intro x u v
    have k := energyDrop (u:=F x) (v:=f x) u (le_trans v h) a j
    simp only [flux]
    rw [unit x ⟨u,v⟩]
    grind)
  have k := DiskProof.powWeak zero_le_one (show 1≤2-L by grind) 4
  have n : 0≤(F L)^2+(f L)^2 := by
    have := sq_nonneg (a:=F L); have := sq_nonneg (a:=f L); grind
  have := mul_le_mul_of_nonneg_right k n
  grind

#print axioms path
end Rival
end Prism.JunctionLink
