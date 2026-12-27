import FixedPair
import ArborInverse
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


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

/-- A fall by half of L forces a substantial derivative in reciprocal coordinates. -/
theorem descent (hc : CompleteUnit R) (d : Moments.Ladder m (n+1))
    (sp : 0<s) (sh : s<h) (lp : 0<L)
    (drop : L≤2*(m 0 s-m 0 h)) :
    ∃ t,s<t ∧ t<h ∧ s*L≤2*t^2*m 1 t := by
  have recp := Arbor.reciprocal (Moments.Der.id (R:=R)) (fun _ p => p)
  have der := ((Moments.Der.const (s*L)).mul recp).sub
    ((Moments.Der.const 2).mul (d 0 (by omega)))
  apply Classical.byContradiction
  intro bad
  have rise := der.decreases hc sp (le_of_lt sh) (by
    intro t u v
    have e : ¬s*L≤2*t^2*m 1 t := fun l => bad ⟨t,u,v,l⟩
    have p := lt_trans sp u
    apply (mul_le_mul_iff_of_pos_left (square p)).mp
    rw [Semiring.natCast_one]
    have e' : t^2*(s*L*(-1*t⁻¹*t⁻¹))= -(s*L) := by
      have := Field.mul_inv_cancel (show t≠0 by grind); grind
    clear der recp d bad
    grind)
  clear der recp d bad
  have eq : s*L*s⁻¹=L := by
    have := Field.mul_inv_cancel (show s≠0 by grind);grind
  rw [eq] at rise
  have := mul_pos (mul_pos sp lp) (inv_pos_iff.mpr (lt_trans sp sh))
  grind

#print axioms descent

end Horizon
end Prism
