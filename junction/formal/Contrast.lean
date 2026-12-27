import ContrastWells
import ContrastLow
import ContrastTurn
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}

def Gap (hc:CompleteUnit R) :=
  ∃ H:R,1<H ∧ ∀ {b c x y K:R} {w₀ w₁ w₂:R → R} (g:Arbor.Medium w₀ w₁ w₂ b c x y K)
    {f:R → R}, K≤H → Result g hc f → Conclusion f

theorem fromHigh (hc:CompleteUnit R) (v:High hc) : Gap hc := by
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  obtain ⟨L,H,p,q,s⟩ := outside hc v
  obtain ⟨J,a,j⟩ := boundedContrast hc p
  obtain ⟨t,b,c,d⟩ := smaller (show 0<H-1 by grind) (show 0<J-1 by grind)
  obtain ⟨w,u,g,h⟩ := smaller b zero_lt_one
  refine ⟨1+w,by grind,?_⟩
  intro b c x y K w₀ w₁ w₂ g f l r
  by_cases z:L≤x ∨ L≤y
  · apply wells hc e g _ r
    intro m o
    have o₀ : ArmAbs.Report m 1 := upward hc o.1 (s g o (by grind) (by grind) z)
    intro n t F i
    have := o₀ i
    omega
  exact j g (by grind) (by grind) (by grind) r

theorem Gap.physical (v:Gap hc) :
    ∃ H:R,1<H ∧ ∀ {b c x y K:R} {w₀ w₁ w₂:R → R} (g:Arbor.Medium w₀ w₁ w₂ b c x y K),
      K≤H → ArmAbs.Closed (physicalMean g hc) 2 ∧
      ∀ x y,0<x → 0<y → Global (physicalMean g hc) x → Global (physicalMean g hc) y → x=y := by
  obtain ⟨H,p,q⟩ := v
  refine ⟨H,p,?_⟩
  intro b c x y K w₀ w₁ w₂ g l
  obtain ⟨u,j⟩ := q g l (canonical hc g)
  exact ⟨u,fun x y a b i j₀=>j x y a b i.well j₀.well⟩

#print axioms boundedContrast
#print axioms smallUp
#print axioms fromHigh
#print axioms Gap.physical
end Contrast
