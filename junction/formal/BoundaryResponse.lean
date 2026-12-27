import BoundaryShell
import SmoothResponse
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

variable {ε : R} {E₀ : R → R} {G₀ : Join.Grid E₀ n z d s L ε}

noncomputable def Shell.Rho (F : Shell G₀ D X B K b mode) (p : Nat → R) (r : R) : R := by
  classical
  exact if hp : Deck (2*n) (64*z) p then r*(F.solver p hp).model.rho r else 0

noncomputable def Shell.Y (F : Shell G₀ D X B K b mode) (p : Nat → R) (r : R) := b*F.Rho p r

theorem Shell.rawEq (F : Shell G₀ D X B K b mode) (hp : Deck (2*n) (64*z) p) (r : R) :
    F.Rho p r=r*(F.solver p hp).model.rho r := by
  classical
  unfold Rho; exact dif_pos hp

theorem Shell.Yeq (F : Shell G₀ D X B K b mode) (hp : Deck (2*n) (64*z) p) (r : R) :
    F.Y p r=r*(b*(F.solver p hp).model.rho r) := by
  rw [Shell.Y,F.rawEq hp];grind

theorem Shell.scalar (F : Shell G₀ D X B K b mode) (hr : 0≤r) :
    Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p => F.Y p r) :=
  (Scalar.const b).mul (responseContinuous F.seg F.solver F.vary (fun _ q=>F.rawEq q) hr)

theorem Shell.mass (F : Shell G₀ D X B K b mode) (hp : Deck (2*n) (64*z) p) :
    B<b*(F.seg p hp).mass := by
  have i:=F.left
  have j:=F.right
  have h:=F.base.mass hp
  have m := F.close p hp X ⟨le_of_lt (F.seg p hp).len,le_refl _⟩
  have u:=mul_le_mul_of_nonneg_left (le_trans m.2 F.small) (le_of_lt i)
  have q := physicalMass (F.base.installed p hp).arm (F.raw p hp) (inv_pos_iff.mpr i) rfl
  unfold Segment.mass at q h ⊢
  rw [q] at u
  rw [show ∀ x y:R,b*(b⁻¹*x-y)=x-b*y by
        intro x y
        rw [show b*(b⁻¹*x-y)=(b*b⁻¹)*x-b*y by grind,Field.mul_inv_cancel (by grind),Semiring.one_mul]] at u
  have := F.bp
  grind (ematch := 0)

#print axioms Shell.scalar
#print axioms Shell.mass
end Boundary

end Optical.Taper
