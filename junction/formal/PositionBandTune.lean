import PositionBandChart

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Robust Optical.Taper Ripple Switch.BM
namespace PositionBand
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J E : R → R}
variable {Z : Nat → R} {θ φ : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {hc : CompleteUnit R}
variable {ξ ζ η κ a₁ a₂ B₁ B₂ τ : R}
variable {D₀ : Nat → R} {v₀ v₁ v₂ : Nat → R → R}

/- A common target with a margin on the whole cube before smoothing. -/
section Chart
variable (p : Plan M u T d α D₀ n k)
    (cfg : Pairing a₁ a₂ B₁ B₂ X Y K b c d T)
    (r₀ : Position.Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (e₀ : Exponential E)
    (ins₁ : Installed E (dilate a₁ D₀) n v₁) (ins₂ : Installed E (dilate a₂ D₀) n v₂)
    (y₀ : Brouwer.Box k θ)
    (o : Position.Readout (coat a₁ B₁ K α v₁ k θ) (coat a₂ B₂ K α v₂ k θ)
      X Y K P₀ T₀ V₀ W₀ F)
include p cfg r₀ e₀ ins₁ ins₂ y₀ o

theorem margin (ap : 0<A) (level₀ : A*a₁*a₂=T*b*c) :
    SoftBarrier.Margin (edge u D₀) T k (1+α) ((1-3*α)*A) (α^2*A) θ F := by
  have la := cfg.one.pos
  have lb := cfg.two.pos
  have a := mul_pos p.ap ap
  have s := mul_pos p.ap a
  have := mul_le_mul_of_nonneg_right p.tiny (le_of_lt a)
  constructor
  · intro r hr quiet
    have h₁ := wall p cfg r₀ e₀ ins₁ ins₂ y₀ o hr quiet
    have h : (1-2*α)*A≤F r := by
      apply (mul_le_mul_iff_of_pos_right la).mp
      apply (mul_le_mul_iff_of_pos_right lb).mp
      rw [←level₀] at h₁
      grind (ematch := 0)
    grind (ematch := 0)
  intro i hi one
  obtain ⟨r,w,h₁⟩ := dip p cfg r₀ e₀ ins₁ ins₂ y₀ o i hi one
  have h : F r<(1-4*α)*A := by
    apply (mul_lt_mul_iff_of_pos_right la).mp
    apply (mul_lt_mul_iff_of_pos_right lb).mp
    rw [←level₀] at h₁
    grind (ematch := 0)
  exact ⟨r,w,by grind (ematch := 0)⟩
end Chart

theorem tune (design : Boundary.Design R) (hc : CompleteUnit R)
    (p : Plan M u T d α D₀ n k) (cfg : Pairing a₁ a₂ B₁ B₂ X Y K b c d T)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (kp : 1≤K) :
    ∃ w v F, design.accepts w ∧ design.accepts v ∧
      Position.Physical hc b c X Y K w v F ∧ Ridge k (1+α) F := by
  have la := cfg.one.pos
  have lb := cfg.two.pos
  have xp : 0<X := by have := cfg.one.fit;grind
  have yp : 0<Y := by have := cfg.two.fit;grind
  obtain ⟨A,ap,lvl⟩ := splitTol (mul_pos (mul_pos p.bp bp) cp) (mul_pos la lb)
  have ll : A*a₁*a₂=T*b*c := by grind
  obtain ⟨E,e₀⟩ := Switch.BM.existsExp hc
  obtain ⟨_,_,_,_,_,_,_,_,r₀⟩ := Position.route hc bp cp unit
  have p₁ := mapped p cfg.one
  have p₂ := mapped p cfg.two
  obtain ⟨v₁,t₁⟩ := p₁.setup hc e₀
  obtain ⟨v₂,t₂⟩ := p₂.setup hc e₀
  have pos := mul_pos (Robust.psq p.ap) ap
  exact Position.install (T := (1-3*α)*A)
    (U₀ := coat a₁ B₁ K α v₁ k) (U₁ := coat a₂ B₂ K α v₂ k)
    design r₀ xp yp kp pos p.bands
    (fun _ h => segment p₁ t₁ cfg.one.toCore hc h)
    (fun _ h => segment p₂ t₂ cfg.two.toCore hc h)
    (lip p₁ t₁ cfg.one.toCore) (lip p₂ t₂ cfg.two.toCore)
    (fun _ y _ o => margin p cfg r₀ e₀ t₁ t₂ y o ap ll)

#print axioms tune

end PositionBand
