import FixedPosition
import FixedCopies
noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}

/-- Arbitrary admissible densities with prescribed exact branch lengths. -/
def Prescribed (b c K L₁ L₂:ℝ) (n:ℕ):=
  ∃ (w v z:ℝ→ℝ) (g:Medium w v z b c L₁ L₂ K),
    GlobalRates (physicalMean g complete) n

theorem widen (h:SmoothFixed b c K L₁ L₂ n) : Prescribed b c K L₁ L₂ n:=by
  obtain ⟨w,v,_,_,g,_,a⟩:=h
  exact ⟨_,_,_,g,a⟩

theorem allowCaps (h:Prescribed b c K L₁ L₂ n) : PossibleFixed b c K L₁ L₂ n:=by
  exact ⟨_,_,le_rfl,le_rfl,h⟩

/-- The growth order is attained by smooth densities with exact lengths.
The upper bound extends to length caps, including zero actual lengths, and
positive stationary roots at one common low level, with multiplicities. -/
theorem positionLaw (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    CountLaw b c K L₁ L₂ (SmoothFixed b c K L₁ L₂) ∧
    CountLaw b c K L₁ L₂ (Prescribed b c K L₁ L₂) ∧
    CountLaw b c K L₁ L₂ (PossibleFixed b c K L₁ L₂) ∧
    (∀ {w v f:ℝ→ℝ} {d e:ℝ} {n:ℕ} (g:Medium w v f b c d e K), d≤L₁ → e≤L₂ →
      Contacts (physicalMean g complete) n →
      (b*c)^(1/4:ℝ)*(n:ℝ)≤10^22*psi K L₁ L₂) ∧
    (10^54<(b*c)^3*psi K L₁ L₂ →
      ∃ m:ℕ, 1≤m ∧ (b*c)^3*psi K L₁ L₂≤10^54*(m:ℝ) ∧ Menu b c K L₁ L₂ m):=by
  refine ⟨fixedOrder kp bp cp unit l r (fun _ h=>h) (fun _ h=>allowCaps (widen h)),
    fixedOrder kp bp cp unit l r (fun _=>widen) (fun _=>allowCaps),
    fixedOrder kp bp cp unit l r (fun _ h=>allowCaps (widen h)) (fun _ h=>h),
    ?_,fixedMenus kp bp cp unit l r⟩
  intro w v f d e n g u i h
  have a:=mul_le_mul_of_nonneg_left (contactUpper g bp u i h)
    (show 0≤(b*c)^(1/4:ℝ) by positivity)
  rw [mul_left_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_left (psiCompare kp bp cp unit l r).2 (by positivity))

#print axioms positionLaw

end Junction
end RealRestart
