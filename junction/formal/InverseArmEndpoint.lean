import InverseArmRamp
import InverseArmZero
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
variable {J : R → Jet R}

/-- An extra competitor at b, the ramp dropping to zero by mass t. -/
def RampTrial (l : Integral R n) (β : R → R) (Z : R → Jet R) (b t : R) :=
  (Z b).v ≤ t⁻¹ + b*amount l β t

theorem Data.initialRamp (h : Data l β g q Z K 0) (c : Curve Z)
    (cap : ∀ x, Within n x → β x ≤ 1) (bp : 0 < b) (p : OnArm l β Z K b) :
    (Z 0).d=amount l β n := by
  rw [h.initialSlope c cap bp p]
  apply l.eq (l.mul _ _ h.density (l.mul _ _ h.flux h.flux))
    (l.mul _ _ h.density (l.mul _ _ (l.rampOk n) (l.rampOk n))) (le_refl _)
    (le_of_lt h.length) (le_refl _)
  intro x xl xu
  rw [h.line (x:=x) ⟨xl,xu⟩]
  unfold ramp; grind

theorem Contacts.endpoint (m : Contacts J Z 0 b) (p : OnArm l β Z K b)
    (cap : ∀ x, Within n x → β x ≤ 1) (u : Quadratic l) (tp : 0<t)
    (tu : t ≤ n) (v : RampTrial l β Z b t) :
    (J 0).v=n⁻¹ ∧
    b*(n-t) ≤ 3*K*(b*(J 0).d-((J b).v-(J 0).v)+(t⁻¹-n⁻¹)) := by
  have bp := m.lt
  obtain ⟨_,_,h⟩ := p 0 (le_refl _) (le_of_lt bp)
  have f := h.value0
  have k := h.initialRamp m.d cap bp p
  have e := m.meet
  have a := m.meet0
  have g := rampGain l h.density h.lower u tp tu
  have j := mul_le_mul_of_nonneg_left g (le_of_lt bp)
  have s := mul_le_mul_of_nonneg_left m.slopes.1 (le_of_lt (mul_pos h.cap bp))
  have x := mul_le_mul_of_nonneg_left (show (Z b).v ≤ t⁻¹ + b*amount l β t from v)
    (le_of_lt h.cap)
  have := congrArg (fun y => K*b*y) k
  have := congrArg (K*·) f
  have := congrArg (K*·) e
  have := congrArg (K*·) a
  grind

#print axioms Contacts.endpoint
end InverseArm
