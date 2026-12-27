import BoundaryResponse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

theorem Shell.lower {G : Join.Grid E₀ n z d s L (ε/2)}
    (F : Shell G D X B K b mode) (hp : Deck (2*n) (64*z) p)
    (hr : 0≤r) (l : 1≤x) (j : x≤L) (eq : r*B=x^2-1) (f : x*d*(1-y)=1+y) :
    D*(x-1)*(1+(1+y)*Taper.read p (2*n) y)-D*ε*(x-1)≤F.Y p r := by
  have a:=F.base.lower hp hr l j eq f
  rw [F.base.Yeq hp] at a
  rw [F.Yeq hp]
  obtain ⟨v⟩:=solverExists (F.raw p hp)
  have g:=F.left
  have u:=smoothReal v (F.solver p hp) hr (by grind : B*r=x^2-1)
    F.bp l j F.bound (F.close p hp)
  rw [physicalResponse (F.base.solver p hp) v (inv_pos_iff.mpr g) rfl hr] at u
  have u₁:=mul_le_mul_of_nonneg_left u (le_of_lt g)
  rw [show ∀ x y:R,b*(b⁻¹*x-y)=x-b*y by
        intro x y
        rw [show b*(b⁻¹*x-y)=(b*b⁻¹)*x-b*y by grind,Field.mul_inv_cancel (by grind),Semiring.one_mul]] at u₁
  have y₁ :=mul_le_mul_of_nonneg_right (le_trans F.right F.dp)
    (mul_nonneg (le_of_lt G.ep) (show 0≤x-1 by grind))
  have l₁ : ε=2*(ε/2):=by grind
  have :=congrArg (fun t => D*t*(x-1)) l₁
  grind (ematch := 0)

#print axioms Shell.lower
end Boundary

end Optical.Taper
