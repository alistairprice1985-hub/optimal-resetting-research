import VaporFar
import TowerProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
def nimbusFactor (a δ : R) : Map R := fun z => (z+real a)*real ((a+δ)⁻¹)
theorem nimbusGerm (a δ : R) (z : C R) (j : Nat) : Germ j (nimbusFactor a δ) z :=
  (Germ.id.add (Germ.const _)).mul (Germ.const _)
theorem nimbusSize (hp : 0<δ) (p : 0<a) (l : mag z≤288*δ) : mag (nimbusFactor a δ z)≤512 := by
  have t := magAdd z (real a)
  rw [magReal (le_of_lt p)] at t
  have w : 0<a+δ := by grind
  have v := le_of_lt (inv_pos_iff.mpr w)
  rw [nimbusFactor,magMul,magReal v]
  have y := mul_le_mul_of_nonneg_right (show mag (z+real a)≤512*(a+δ) by grind) v
  rw [Semiring.mul_assoc,Field.mul_inv_cancel (by grind)] at y
  grind
theorem nimbusReal (a δ x : R) : nimbusFactor a δ (real x)=real ((x+a)*(a+δ)⁻¹) := by
  unfold nimbusFactor
  apply Bridge.ext <;> simp <;> grind

theorem nimbusMul (i : mag u≤x) (j : mag z≤y) : mag (u*z)≤x*y := by
  rw [magMul]
  exact le_trans (mul_le_mul_of_nonneg_right i (magNN _))
    (mul_le_mul_of_nonneg_left j (le_trans (magNN _) i))

theorem clearProduct {m : Nat} (hp : 0<δ) (pos : ∀ i,i<m → 0<μ i) :
    ∃ Q : Map R, (∀ z,mag z≤288*δ → ∀ j,Germ j Q z) ∧
    (∀ z,mag z≤288*δ → mag (Q z)≤2^(9*m)) ∧ ∀ x,Q (real x)=real (Tower.product μ δ m x) := by
  induction m with
  | zero =>
    refine ⟨fun _ => real 1,fun _ _ _ => Germ.const _,?_,fun x => rfl⟩
    intro z _
    rw [magReal zero_le_one];grind
  | succ m ih =>
    obtain ⟨Q,g,b,t⟩ := ih (fun i l => pos i (by omega))
    refine ⟨fun z => Q z*nimbusFactor (μ m) δ z,fun z l j => (g z l j).mul (nimbusGerm _ _ _ _),?_,?_⟩
    · intro z l
      rw [show 9*(m+1)=9*m+9 by omega,Semiring.pow_add,show (2:R)^9=512 by grind]
      exact nimbusMul (b z l) (nimbusSize hp (pos m (by omega)) l)
    intro x
    dsimp only
    rw [t,nimbusReal,Tower.product]
    apply Bridge.ext <;> simp <;> grind
#print axioms clearProduct
end Prism.Backdrop
