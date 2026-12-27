import PositionBandPrice
import PositionBandScale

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

/-- Pairing conditions. The asymmetric term enters only at very low rates. -/
structure Pairing (a₁ a₂ B₁ B₂ X Y K b c d T : R) : Prop where
  one : Arm a₁ B₁ X K b d T
  two : Arm a₂ B₂ Y K b d T
  path : 2*d=c
  cost : 10^6*T*b≤K*a₁*a₂^2 ∨ 10^6*T*b≤K*a₂*a₁^2

variable (p : Plan M u T d α D₀ n k)
    (cfg : Pairing a₁ a₂ B₁ B₂ X Y K b c d T)
    (r₀ : Position.Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (e₀ : Exponential E)
    (ins₁ : Installed E (dilate a₁ D₀) n v₁) (ins₂ : Installed E (dilate a₂ D₀) n v₂)
    (y₀ : Brouwer.Box k θ)
    (o : Position.Readout (coat a₁ B₁ K α v₁ k θ) (coat a₂ B₂ K α v₂ k θ)
      X Y K P₀ T₀ V₀ W₀ F)
include p cfg r₀ e₀ ins₁ ins₂ y₀ o

theorem wall (rates : 0≤r) (quiet : Robust.Quiet (edge u D₀) T k θ r) :
    (1-2*α)*(T*b*c)≤F r*a₁*a₂ := by
  obtain ⟨ρ,σ,_,_,_,_,h,j,eq⟩ := o.value r rates
  have b₀ := r₀.bounds rates
  rw [eq]
  by_cases low : 64*T*r≤1
  · have v := Position.reservePrice b₀ h.positive j.positive cfg.one.pos cfg.two.pos p.bp low
      cfg.one.cost cfg.two.cost cfg.cost
      (reserve (mapped p cfg.one) ins₁ cfg.one.toCore h)
      (reserve (mapped p cfg.two) ins₂ cfg.two.toCore j)
    have q := mul_pos (mul_pos p.bp r₀.first) r₀.last
    have := mul_pos p.ap q
    grind (ematch := 0)
  have rp : 0<r := by
    by_cases zero : r=0
    · rw [zero] at low
      grind
    grind
  obtain ⟨η,yp,rel⟩ := DiskProof.positiveRoot hc (mul_pos p.bp rp)
  have work : 1≤8*η := by apply Bridge.sq_le (by grind);grind
  obtain ⟨H,hp,ha,hy,_⟩ := load p cfg.one ins₁ e₀ y₀ h rp yp rel work
  obtain ⟨J,jp,ja,jy,_⟩ := load p cfg.two ins₂ e₀ y₀ j rp yp rel work
  have q := p.chartQuiet quiet yp rel
  exact wallPrice b₀ rp yp cfg.one.pos cfg.two.pos rel ha ja hp jp (hy q) (jy q) p.tiny

theorem dip (i : Nat) (hi : i<k) (on₀ : θ i=1) :
    ∃ r,Within (edge u D₀) T i r ∧ F r*a₁*a₂ < (1-4*α)*(T*b*c) := by
  obtain ⟨r,η,l,rp,small,yp,e,knot,large⟩ := p.sample hc hi
  have v : 1≤α*(c*η) := by rw [←cfg.path];grind
  have w : 1≤α*η := by
    have := mul_le_mul_of_nonneg_right (show c≤1 by have := r₀.first;have := r₀.unit;grind)
      (le_of_lt (mul_pos p.ap yp))
    grind
  have work : 1≤8*η := by
    have := mul_le_mul_of_nonneg_right p.tiny (le_of_lt yp)
    grind
  obtain ⟨ρ,σ,_,_,_,_,h,j,eq⟩ := o.value r (le_of_lt rp)
  obtain ⟨H,hp,ha,_,hy⟩ := load p cfg.one ins₁ e₀ y₀ h rp yp e work
  obtain ⟨J,jp,ja,_,jy⟩ := load p cfg.two ins₂ e₀ y₀ j rp yp e work
  have sharp := Position.sharp r₀ (le_of_lt rp) (by have := p.tiny;grind)
  refine ⟨r,l,?_⟩
  rw [eq]
  exact dipPrice (r₀.bounds (le_of_lt rp)) sharp rp yp
    cfg.one.pos cfg.two.pos cfg.one.small cfg.two.small e ha ja hp jp
    (hy i hi on₀ knot w) (jy i hi on₀ knot w) p.tiny small v

#print axioms wall
#print axioms dip

end PositionBand
