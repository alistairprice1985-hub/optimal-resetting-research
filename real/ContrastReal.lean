import HomogeneousReal
import FarArmUniform

namespace RealRestart
open Prism.JunctionLink Arbor

/-- A single open interval of contrasts works for every regulated density,
every allowed junction position and all pairs of finite reflecting lengths.
Multiplicity counts include the endpoint. At most one strictly positive
rate can be a local or global minimum. If either arm is sufficiently long
there is exactly one local minimum on the entire closed half-line, and it
is global. -/
theorem smallContrast :
    ∃ H L:ℝ,1<H ∧ 0<L ∧ ∀ {b c d e K:ℝ} {w u v:ℝ→ℝ}
      (g:Medium w u v b c d e K), K≤H →
      ArmAbs.Closed (physicalMean g complete) 2 ∧
      (∀ x y,0<x → 0<y → Short.Well (physicalMean g complete) x →
         Short.Well (physicalMean g complete) y → x=y) ∧
      (∀ x y,0<x → 0<y → Global (physicalMean g complete) x →
         Global (physicalMean g complete) y → x=y) ∧
      ((L≤d ∨ L≤e) → FarArm.Rigid (physicalMean g complete)) := by
  obtain ⟨H,L,i,j,p⟩:=FarArm.uniform complete
  refine ⟨H,L,i,j,?_⟩
  intro b c d e K w u v g q
  obtain ⟨⟨h,m⟩,r⟩:=p g q
  exact ⟨h,m,fun x y xp yp a b=>m x y xp yp a.well b.well,r⟩

#print axioms smallContrast
end RealRestart

