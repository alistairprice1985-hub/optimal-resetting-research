import InverseArmFlat
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
namespace Data
variable (h : Data l β g q Z K 0)
include h

theorem lowerPotential {f w : R → R} (cap : ∀ x, Within n x → β x ≤ 1)
    (m : Data l β f w Z K r) : l.potential β q ≤ l.potential β w+2*n^3*r := by
  have u := l.mul _ _ h.density (l.mul _ _ h.flux h.flux)
  have v := l.mul _ _ h.density (l.mul _ _ m.flux m.flux)
  have t := l.mono 0 n _ _ (le_refl _) (le_of_lt h.length) (le_refl _) u
    (l.add _ _ v (l.constant (2*n*n*r))) (by
      intro x xl xu
      have i : Within n x := ⟨xl,xu⟩
      have z := m.lowerFlux cap i
      rw [← h.line i] at z
      have a := mul_le_mul_of_nonneg_left (show q x-w x ≤ n*n*r by grind) (h.qn _ i)
      have b := mul_le_mul_of_nonneg_right (h.uq i)
        (mul_nonneg (mul_nonneg (le_of_lt h.length) (le_of_lt h.length)) m.rate)
      have := sq_nonneg (a:=q x-w x)
      have d := mul_le_mul_of_nonneg_left (show q x*q x-w x*w x ≤ 2*n*n*r by grind) (h.beta i)
      have := mul_le_mul_of_nonneg_right (cap x i)
        (mul_nonneg (mul_nonneg (le_of_lt h.length) (le_of_lt h.length)) m.rate)
      grind)
  rw [l.sum _ _ _ _ (le_refl _) (le_of_lt h.length) (le_refl _) v (l.constant _),
      l.unit _ _ _ (le_refl _) (le_of_lt h.length) (le_refl _)] at t
  unfold Integral.potential
  grind

theorem initialSupport {f w : R → R} (cap : ∀ x, Within n x → β x ≤ 1)
    (m : Data l β f w Z K r) :
    (Z 0).v+r*(l.potential β q-2*n^3*r) ≤ (Z r).v := by
  have := mul_le_mul_of_nonneg_left (h.lowerPotential cap m) m.rate
  have := m.major 0 (le_refl _)
  have := m.energy
  grind

theorem initialSlope (c : Curve Z) (cap : ∀ x, Within n x → β x ≤ 1)
    (bp : 0 < b) (p : OnArm l β Z K b) : (Z 0).d=l.potential β q := by
  have a := c.diff.sub ((D.const (Z 0).v).add (D.id.mul
    ((D.const (l.potential β q)).sub ((D.const (2*n^3)).mul D.id))))
  have u := (a.well (x:=0) ⟨le_refl _,b,bp,by
    intro r rl _ ru
    obtain ⟨_,_,m⟩ := p r rl (by grind)
    have := h.initialSupport cap m
    grind⟩).1
  have d := ((D.const (l.mass g)).add (D.id.mul (D.const (l.potential β q)))).sub c.diff
  have j := (d.well (x:=0) ⟨le_refl _,b,bp,by
    intro r rl _ _
    have := h.major r rl
    have := h.energy
    grind⟩).1
  grind

theorem initialCurvature (hc : CompleteUnit R) (c : Curve Z)
    (cap : ∀ x, Within n x → β x ≤ 1) (bp : 0 < b) (p : OnArm l β Z K b) :
    1 ≤ 2112*(-(Z 0).dd)*K^2*(inertia Z 0)^3 := by
  let z := (8*l.mass g)⁻¹
  have zp : 0 < z := inv_pos_iff.mpr (by have := h.mp; grind)
  have cut : 8*z*l.mass g=1 := by
    have := congrArg (·*1) (Field.inv_mul_cancel (show 8*l.mass g ≠ 0 by have := h.mp; grind))
    unfold z; grind
  rw [h.exactI c]
  have j := h.weightBound zp cut
  apply curvatureAlgebra h.mp h.cap zp cut (h.areaBound zp cut) h.rateBound h.rate
    (h.loadBound zp cut) j.1 j.2
  apply variational (w:=l.weight β z) hc c h.rate (by grind)
  intro t s sp
  apply le_trans (h.test z zp (h.room zp cut) ((s-0)*t) s sp)
  rw [trial,h.energy,h.initialSlope c cap bp p]
  grind

#print axioms initialSlope
#print axioms initialCurvature
end Data
end InverseArm
