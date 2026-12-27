import RegInverse
import CorrectBridge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

open InverseArm

/-- The parameters and functions are those of a physical reflecting
segment. No variational bounds are part of this definition. -/
inductive IsArm (K : R) : (n : R) → InverseArm.Integral R n → (R → R) → (R → Jet R) → Prop
  | mk {w : R → R} {L : R} {d : Segment w L K} (p : Solver d) :
      IsArm K d.mass (dar d.complete d.mass) d.beta p.Z

theorem IsArm.certified {l : InverseArm.Integral R n} {β : R → R} {Z : R → Jet R}
    (h : IsArm K n l β Z) (b : R) :
    Curve Z ∧ OnArm l β Z K b ∧ (∀ x, Within n x → β x ≤ 1) ∧ Quadratic l ∧
    (0 ≤ b → ∀ t, 0 < t → t ≤ n → RampTrial l β Z b t) := by
  cases h with
  | @mk w L d p =>
    exact ⟨p.reciprocalCurve,p.onArm b,fun _ hx => (d.betaBounds hx).2.2,
      quadratic d.complete _,fun hb _ ht m => p.ramp hb ht m⟩

theorem _root_.Correct.PhysicalLimit.fromSegments (a : Correct.PhysicalLimit R)
    (h : Correct.Late (fun i => let p := a.f i
      p.a=0 ∧ IsArm p.K p.n p.l p.β p.Z)) : a.endpoint := by
  apply h.imp
  intro i h
  let p := a.f i
  have k : 0 ≤ p.b := by rw [p.root]; exact le_of_lt (mul_pos p.tp p.tp)
  obtain ⟨u,v⟩ := h
  obtain ⟨_,_,t,z,y⟩ := v.certified p.b
  exact ⟨u,t,z,y k⟩

#print axioms IsArm.certified
#print axioms Correct.PhysicalLimit.fromSegments

end Short.RI
