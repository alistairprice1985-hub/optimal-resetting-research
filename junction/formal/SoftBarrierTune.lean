import SoftBarrierBound
import RippleTune

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper
namespace SoftBarrier
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}

open Brouwer Ripple
variable {Φ U₀ : (Nat → R) → R → R}

/-- The bounds are uniform in the rate for each parameter. -/
def LocalMotion (k : Nat) (Φ : (Nat → R) → R → R) :=
  ∀ θ, Box k θ → ∀ e:R, 0<e → ∃ d:R, 0<d ∧
  ∀ η, Box k η → Near k d θ η → ∀ r, 0≤r → r≤1 →
    Φ θ r-Φ η r≤e ∧ Φ η r-Φ θ r≤e

theorem reverse (a : nearWeight L e w U) : nearWeight L e U w := by
  intro x l
  have := a _ l
  grind

theorem motion (h : 0<H) (a : Control X Y K H P₀ T₀ V₀ W₀)
    (s : ∀ θ, Box k θ → Readout (U₀ θ) X Y K P₀ T₀ V₀ W₀ (Φ θ))
    (u : Bern.UniformOn k (Box k) (X+Y) (fun θ => I (U₀ θ))) : LocalMotion k Φ := by
  intro θ v e ep
  obtain ⟨t,l,b₀⟩ := splitTol ep h
  obtain ⟨d,j,p⟩ := u θ v t l
  refine ⟨d,j,?_⟩
  intro η v' r₀ r i g
  have z : nearWeight (X+Y) t (U₀ θ) (U₀ η) := p η v' r₀
  rw [←b₀]
  exact ⟨a (s θ v) (s η v') (le_of_lt l) z i (by grind),
    a (s η v') (s θ v) (le_of_lt l) (reverse z) i (by grind)⟩

/-- The same box argument as in Ripple.Bands.tune with a modulus
allowed to depend on the base point, as given by Boundary.Design. -/
theorem tune (hc : CompleteUnit R) (p : Bands Z B k)
    (a : ∀ θ, Box k θ → Surface Z B k q T θ (Φ θ)) (v : LocalMotion k Φ) :
    ∃ θ, Box k θ ∧ Ridge k q (Φ θ) := by
  obtain ⟨μ,u⟩ := p.pick hc a
  have c₀ : ContinuousOn k (Box k) (fun θ i => T-μ θ i) := by
    intro θ j ε e
    obtain ⟨δ,l,b₀⟩ := v θ j ε e
    refine ⟨δ,l,?_⟩
    intro η z y i h
    have := p.minChange h (u θ j i h) (u η z i h) (fun r w t => (b₀ η z y r w t).1)
    have := p.minChange h (u η z i h) (u θ j i h) (fun r w t => (b₀ η z y r w t).2)
    grind
  have l₀ (θ : Nat → R) (j : Box k θ) (i : Nat) (l : i<k) (z : θ i=0) : T-μ θ i≤0 := by
    obtain ⟨r,d,e,t,_⟩ := u θ j i l
    have := (a θ j).wall r (le_trans (le_of_lt (level_pos p.kp (p.pos _))) d) (p.face z d e)
    grind
  have h₀ (θ : Nat → R) (j : Box k θ) (i : Nat) (l : i<k) (z : θ i=1) : 0≤T-μ θ i := by
    obtain ⟨r,⟨d,e⟩,t⟩ := (a θ j).dip i l z
    obtain ⟨_,_,_,_,j₀⟩ := u θ j i l
    have := j₀ _ (le_of_lt d) (le_of_lt e)
    grind
  obtain ⟨θ,i,v₀⟩ := miranda hc c₀ l₀ h₀
  refine ⟨θ,i,p.ridge (a θ i) ?_⟩
  intro j l
  have z := v₀ j l
  rw [show T=μ θ j by grind]
  exact u θ i j l

#print axioms tune
end SoftBarrier
