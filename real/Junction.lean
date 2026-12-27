import Realize
import PrismStationary
import HorizonMain
import CorrectRealize
import CorrectUniform

namespace RealRestart
open Arbor Moments Correct

/-- Dyadic stationary-count bound, valid also at zero side lengths. -/
theorem stationary {w u v : ℝ → ℝ} {b c d e K t : ℝ} {n k : ℕ} {τ : ℕ → ℝ}
    (g : Medium w u v b c d e K) (i : Allowed d K k) (j : Allowed e K k)
    (roots : Roots (Stationary (g.meanTable complete)) n t τ) :
    (n:ℝ)^4 ≤ 1000000000000000*16004^12*K*(1+(k:ℝ))^2 :=
  Prism.stationary complete g i j roots

/-- Strict lower and upper comparisons in the first correction to 2/9.
    The endpoint case specifies two coexisting optima with one at zero.
    For an upper comparison the longer side may have any fixed length. -/
theorem correction {ξ L u v : ℝ} (xp : 0<ξ) (sq : ξ^2=2) (lp : 0<L)
    (vp : 0<v) (endpt : Bool)
    (lo : if endpt then 10935*u^4<64*ξ else 3645*u^4<16*ξ)
    (hi : if endpt then 64*ξ<10935*v^4 else 16*ξ<3645*v^4) :
    ∃ h : ℝ, 0<h ∧
      (∀ f : Correct.Tree ℝ, f.e<h → (endpt=true → f.a=0) →
        2+9*f.e*u<9*f.K*f.L^2) ∧
      (∀ e K : ℝ, 0<e → e<h → 1≤K → K*e^8=1 →
        Correct.Reference.Realized e K L v endpt) := by
  have a : 3645*u^4<16*ξ ∨ 10935*u^4<64*ξ := by
    cases endpt
    · exact Or.inl lo
    · exact Or.inr lo
  obtain ⟨h, hp, lower⟩ := Correct.uniformLower complete xp sq a
  obtain ⟨k, kp, upper⟩ := Correct.Reference.existence complete xp sq vp lp endpt hi
  refine ⟨min h k, lt_min hp kp, ?_, ?_⟩
  · intro f s w
    apply lower f (lt_of_lt_of_le s (min_le_left _ _))
    cases endpt
    · exact Or.inl lo
    · exact Or.inr (w rfl)
  intro e K ep es
  exact upper e K ep (lt_of_lt_of_le es (min_le_right _ _))

/-- An upper bound using a dyadic budget on either side alone. -/
theorem shorter {w u v : ℝ → ℝ} {b c d e K t : ℝ} {n k : ℕ} {τ : ℕ → ℝ}
    (g : Medium w u v b c d e K) (l : Allowed d K k ∨ Allowed e K k)
    (roots : Roots (Stationary (g.meanTable complete)) n t τ) :
    (n:ℝ)^4≤1000000000000000*200000^12*K*(1+(k:ℝ))^2 :=
  Prism.Horizon.oneSide complete g l roots

/-- The uniform shrinking-length bound, with no loss at length zero. -/
theorem shrinking {w u v : ℝ → ℝ} {b c d e K L t : ℝ} {n : ℕ} {τ : ℕ → ℝ}
    (g : Medium w u v b c d e K) (l : d≤L ∨ e≤L) (h : L≤1)
    (roots : Roots (Stationary (g.meanTable complete)) n t τ) :
    (n:ℝ)^4≤4000000*200000^4*(1+K*L^2) :=
  Prism.Horizon.short complete g l h roots

#print axioms shorter
#print axioms shrinking
#print axioms stationary
#print axioms correction

end RealRestart

