import FarArmCapped
import Contrast
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Stopped
variable {N₀ : Ultra R} {P₀ Q₀ : R→Prop} {p₀ z₀ d₀ e₀' x₀ y₀ : R→R}
variable {Y₀ : R→R→R}
theorem someWidth (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E) (i : 0<δ) :
    ∃ h,0<h ∧ ¬∃z p d e Y,Data E δ h z p d e Y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨N₀⟩:=Stopped.free (R:=R)
  have v : N₀.ev (fun h=>∃z p d e Y,Data E δ h z p d e Y):=by
    refine N₀.small _ ⟨1,zero_lt_one,?_⟩
    intro h p _
    exact Classical.byContradiction (fun q=>no ⟨h,p,q⟩)
  obtain ⟨z₀,w⟩:=pick 0 v
  obtain ⟨p₀,g⟩:=pick 0 w
  obtain ⟨d₀,b⟩:=pick 0 g
  obtain ⟨e₀',l⟩:=pick 0 b
  obtain ⟨Y₀,s⟩:=pick (fun _=>0) l
  have r : Series E N₀ δ z₀ p₀ d₀ e₀' Y₀:=s
  exact r.absurd hc e₀ i

theorem high (hc : CompleteUnit R) : Contrast.High hc := by
  obtain ⟨E,e₀⟩:=Switch.BM.existsExp hc
  intro δ i
  obtain ⟨h,p,n⟩:=someWidth hc e₀ i
  refine ⟨h⁻¹,1+h,inv_pos_iff.mpr p,by grind,?_⟩
  intro b c d e w₀ w₁ w₂ m v c₀ k r a l j
  by_cases f : 0<(v r).dd
  · exact f
  obtain ⟨z,Y,u⟩:=prepare hc e₀ p i m c₀ k a l j (by grind)
  exact False.elim (n ⟨z,2*b-1,d,e,Y,u⟩)

theorem lowContrast (hc : CompleteUnit R) : Contrast.Gap hc := Contrast.fromHigh hc (high hc)
#print axioms high
#print axioms lowContrast
end FarArm

