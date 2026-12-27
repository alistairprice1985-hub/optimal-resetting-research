import Realize
import RegSharp
import SwitchDense
import SwitchCapacity

namespace RealRestart
open YLow Moments Short Short.Vol Short.RI Short.RI.Occ
variable {w w₁ w₂ : ℝ → ℝ} {L₁ L₂ K K₁ K₂ b c s : ℝ}

theorem sharpBoth (hb : 0 < b) (hl : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2) < 9*s^2) :
    ∃ H₀ : ℝ, ∀ H, H₀ < H → 1 < H ∧ (∃ L, 0 < L ∧ H*L^2=s^2) ∧
      ∀ L, 0 < L → H*L^2=s^2 →
        (∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
          Two b c L 1 H (layer a L K) (layer y (y+t) H)) ∧
        (∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
          Two b c 1 L H (layer y (y+t) H) (layer a L K)) :=
  Short.RI.sharp complete hb hl unit gap

#print axioms sharpBoth

theorem piecewise (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (p : Sided 1 w) (p₁ : Sided L₁ w₁) (p₂ : Sided L₂ w₂)
    (flo : ∀ x, Inside 1 x → 1 ≤ w x) (flo₁ : ∀ x, Inside L₁ x → 1 ≤ w₁ x)
    (flo₂ : ∀ x, Inside L₂ x → 1 ≤ w₂ x) (up : ∀ x, Inside 1 x → w x ≤ K)
    (up₁ : ∀ x, Inside L₁ x → w₁ x ≤ K) (up₂ : ∀ x, Inside L₂ x → w₂ x ≤ K)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K*L₁^2 ≤ 2 ∨ 9*K*L₂^2 ≤ 2)
    (Q : ℝ → ℝ → Obs ℝ → ℝ)
    (law : ∀ r, 0 ≤ r → Law w w₁ w₂ b c L₁ L₂ r (Q r)) :
    ∃ M : ℝ → Jet ℝ, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Expected (Q r) x ↔ x=(M r).v :=
  Short.RI.piecewise complete l₁ l₂ p p₁ p₂ flo flo₁ flo₂ up up₁ up₂ hb hl unit cut Q law

#print axioms piecewise

theorem regulated (speed : Density 1 w)
    (w₁speed : Density L₁ w₁) (w₂speed : Density L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2 ≤ 4*(b^2+c^2) ∨ 9*K₂*L₂^2 ≤ 4*(b^2+c^2)) :
    ∃ M : ℝ → Jet ℝ, Curve M ∧ Unimodal M ∧
      (∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v) ∧
      ∀ r, 0 ≤ r → ∀ P, Law w w₁ w₂ b c L₁ L₂ r P → ∀ x, Expected P x ↔ x=(M r).v :=
  Short.RI.Occ.cutoff complete speed w₁speed w₂speed l₁ l₂ k₁ k₂ hb hl unit cut

#print axioms regulated

/-- Specializations of the switch-count results to the real line. -/
def switches (xs : List Nat) := Switch.eventSwitches (xs:=xs) complete
def dense (k : Nat) := Switch.dense complete k

#print axioms switches
#print axioms dense

end RealRestart
