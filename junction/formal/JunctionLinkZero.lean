import JunctionLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

variable {hc : CompleteUnit R} {g₀ : Medium w₀ w₁ w₂ b c d e K} {l : List R}

/-- The total expected time at zero is independent of the cycle-rate
    table. The formula is valid also for collapsed reflecting edges. -/
theorem EndData.mass (p : EndData L ρ X₁) (hc : CompleteUnit R)
    (l : 0≤L) (h : Density L ρ) : (X₁ 0).v=I ρ L := by
  have v : Leaf ρ L 0 1 0 (I ρ L) := by
    have y := noClock hc h.variation 0 (-(I ρ L))
    refine ⟨_,_,y,?_,?_,?_⟩
    · rw [initial hc h.variation l]; grind
    · rw [h.variation.zero hc l]; grind
    grind
  have z := (p.basal 0).sub v
  rw [show (0:R)-0=0 by grind] at z
  have := p.flux 0 (le_refl _) _ z
  grind

theorem Result.origin (p : Result g₀ hc f) :
    f 0=I (I w₀) 1+I w₁ d+c*I w₂ e := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g₀.lengths
  obtain ⟨s,h₁,h₂⟩ := g₀.floor
  obtain ⟨X,i⟩ := arm hc l₁ h₁ g₀.ceiling.2.1
  obtain ⟨Y,j⟩ := arm hc l₂ h₂ g₀.ceiling.2.2
  have u := originMean hc s i j hb hl unit
  rw [i.mass hc l₁ h₁,j.mass hc l₂ h₂] at u
  exact ((p.spatial _ (le_refl _) _).mp u).symm

noncomputable def physicalMean (g : Medium w₀ w₁ w₂ b c d e K) (hc : CompleteUnit R) (r : R) : R := by
  classical
  exact if r=0 then I (I w₀) 1+I w₁ d+c*I w₂ e else g.meanTable hc 0 r

theorem canonical (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K) :
    Result g hc (physicalMean g hc) := by
  obtain ⟨f,p⟩ := complete hc g
  apply ofSpatial
  intro r h
  apply (p.spatial r h _).mpr
  unfold physicalMean
  split
  · subst r; exact p.origin.symm
  exact (p.positive r (by grind)).symm

#print axioms canonical

end JunctionLink

end Prism
