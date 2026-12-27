import Mathlib.Data.Real.Archimedean
import OnsetSharp
import OccCutoff
import AsymSharp

namespace RealRestart
open Upper Degree FirstStep Transient FiniteChain EventPaid Restart SerialGraph

theorem complete : Upper.CompleteUnit ℝ := by
  intro S hs ok
  have n : Set.Nonempty {x : ℝ | S x} := ⟨0,hs⟩
  have b : BddAbove {x : ℝ | S x} := ⟨1,fun x h => (ok x h).2⟩
  have l := Real.isLUB_sSup n b
  exact ⟨_,fun _ h => l.1 h,fun _ p => l.2 (fun x h => p x h)⟩

variable {H : Mat ℝ} {xs : List Nat} {p : Nat → ℝ → ℝ} {M : Upper.Fn ℝ} {ρ : ℝ}

theorem instantaneous (hH : ∀ i j, Good (H i j))
    (nd : xs.Nodup) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Admissible H xs p t)
    (model : ∀ t, 0 ≤ t → t < ρ → ∀ r, 0 ≤ r → Elapsed H xs p t 0 r (M t r))
    (nc : ∃ r, 0 < r ∧ M 0 r ≠ M 0 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ t r : ℝ, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t :=
  Restart.instantaneous complete hH nd hp norm hρ ok model nc

#print axioms instantaneous

theorem delayed (hH : ∀ i j, Good (H i j))
    (nd : xs.Nodup) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Admissible H xs p t)
    {c : ℝ → ℝ} (hh : Good c) (pos : 0 < c 0)
    (model : ∀ t, 0 ≤ t → t < ρ → ∀ r, 0 ≤ r → Elapsed H xs p t (c t) r (M t r)) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ t r : ℝ, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin M t r → 2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t :=
  Restart.delayed complete hH nd hp norm hρ ok hh pos model

#print axioms delayed

theorem sharpInstant (m : Nat) :
    let N := m+3
    ∃ (a : ℝ) (xs ys : List ℝ) (M : Fn ℝ), 0 < a ∧ xs.length=N ∧ ys.length=N ∧
      Ready (graph a N) (states N) (varying xs ys) N ∧
      (∀ t, -1 ≤ t → t ≤ 1 → ∀ r, 0 ≤ r → ∀ v,
        Elapsed (graph a N) (states N) (varying xs ys) t 0 r v ↔ v = M t r) ∧
      (∀ t : ℝ, -1 ≤ t → t ≤ 1 → M t 0=1) ∧
      (∀ t : ℝ, -1 ≤ t → t ≤ 0 → ∀ r : ℝ, 0 < r → M t 0 < M t r) ∧
      (∀ t : ℝ, 0 < t → 2*t < 1 → ∃ r, Sharp.Minimizes (M t) r) ∧
      (∀ u : ℝ, 0 < u → ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ,
        0 < t → t < δ → Sharp.Minimizes (M t) r →
        0 < r ∧ r < u ∧ -(u*t) ≤ ((m+1:Nat):ℝ)*r^(m+1)+r^(m+1)-t ∧
        ((m+1:Nat):ℝ)*r^(m+1)+r^(m+1)-t ≤ u*t) :=
  Restart.sharpInstant complete m

#print axioms sharpInstant

theorem sharpPaid (m : Nat) :
    let N := m+2
    ∃ (a h : ℝ) (ws : List ℝ) (M : Fn ℝ), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧ ws.length=N ∧
      Ready (graph a N) (states N) (fixed ws) N ∧ Good (fun t => h-t) ∧
      (∀ t, -1 ≤ t → t ≤ h → ∀ r, 0 ≤ r → ∀ v,
        Elapsed (graph a N) (states N) (fixed ws) t (h-t) r v ↔ v = M t r) ∧
      (∀ t, M t 0 = 1-h) ∧
      ∀ u : ℝ, 0 < u → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      t < h ∧ (∃ x, Sharp.Minimizes (M t) x) ∧
      ∀ x, Sharp.Minimizes (M t) x →
         0 < x ∧ x < u ∧
         -(u*t) ≤ ((m+2:Nat):ℝ)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ∧
         ((m+2:Nat):ℝ)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ≤ u*t :=
  Restart.sharpPaid complete m

#print axioms sharpPaid

open YLow Moments Short Short.Vol Short.Phys Short.Phys.Occ
variable {w w₁ w₂ : ℝ → ℝ} {L₁ L₂ K₁ K₂ b c s : ℝ}

theorem cutoff (speed : Speed 1 w)
    (w₁speed : Speed L₁ w₁) (w₂speed : Speed L₂ w₂)
    (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (k₁ : ∀ t, Inside L₁ t → w₁ t ≤ K₁)
    (k₂ : ∀ t, Inside L₂ t → w₂ t ≤ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K₁*L₁^2 ≤ 4*(b^2+c^2) ∨ 9*K₂*L₂^2 ≤ 4*(b^2+c^2)) :
    ∃ M : ℝ → Jet ℝ, Curve M ∧ Unimodal M ∧
      (∀ r, 0 ≤ r → ∀ x, Mean w w₁ w₂ b c L₁ L₂ r x ↔ x=(M r).v) ∧
      ∀ r, 0 ≤ r → ∀ P, Law w w₁ w₂ b c L₁ L₂ r P → ∀ x, Expected P x ↔ x=(M r).v :=
  Short.Phys.Occ.cutoff complete speed w₁speed w₂speed l₁ l₂ k₁ k₂ hb hl unit cut

#print axioms RealRestart.cutoff

open Asym

theorem sharp (hb : 0 < b) (h : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2)<9*s^2) :
    ∃ H₀ : ℝ, ∀ H, H₀ < H → 1 < H ∧ (∃ L, 0 < L ∧ H*L^2=s^2) ∧
      ∀ L, 0 < L → H*L^2=s^2 → Tie b c H L :=
  Asym.sharp complete hb h unit gap

#print axioms sharp

end RealRestart
