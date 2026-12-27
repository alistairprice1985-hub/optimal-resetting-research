import MultipleSpeeds
import ArmAbsSharp

namespace RealRestart
open Prism.JunctionLink Arbor

theorem homogeneous {w u v : ℝ → ℝ} {b c d e K : ℝ}
    (g : Medium w u v b c d e K)
    (h₁ : ∀ t,Short.Vol.Inside d t → u t=u 0)
    (h₂ : ∀ t,Short.Vol.Inside e t → v t=v 0) :
    ArmAbs.Conclusion g complete (physicalMean g complete) :=
  ArmAbs.physical complete g h₁ h₂

/-- Exactly three simple positive stationary points, exactly two local
    minima, both global. The rate zero is strictly suboptimal. -/
theorem homogeneousSharp :
    ∃ b p:ℝ, b+b=1 ∧ Twin.Admissible p ∧ ∃ f, Twin.Physical complete b p f ∧
      ∃ M:ℕ → ℝ → ℝ, ArmAbs.Chain M ∧ (∀ r,0≤r → M 0 r=f r) ∧
      ∃ x z y:ℝ, 0<x ∧ x<z ∧ z<y ∧ M 1 x=0 ∧ M 1 z=0 ∧ M 1 y=0 ∧
        f x=f y ∧ f x<f z ∧ f x<f 0 ∧
        (∀ t,0≤t → M 1 t=0 → (t=x ∨ t=z ∨ t=y) ∧ M 2 t≠0) ∧
        (∀ t,Global f t ↔ t=x ∨ t=y) ∧ (∀ t,Short.Well f t ↔ t=x ∨ t=y) :=
  ArmAbs.sharp complete

#print axioms homogeneous
#print axioms homogeneousSharp
end RealRestart

