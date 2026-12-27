import SoftBarrierInstall
import RippleChart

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

open Ripple
variable {D₀ : Nat → R} {v₀ : Nat → R → R} {E : R → R}

/-- Keep the explicit wall estimate used in Ripple.Plan.chart. -/
theorem wall (p : Plan M u B b α D₀ n k) (j₀ : Installed E D₀ n v₀)
    (e₀ : Switch.BM.Exponential E) (r₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (a : 2*b≤X) (d : 2*b≤Y) (y : Brouwer.Box k θ)
    (v : Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ F) (hr : 0≤r)
    (quiet : Quiet (edge u D₀) B k θ r) :
    (1-2*α)*(B*b*c)≤F r := by
  obtain ⟨ρ,σ,_,_,_,_,h,z,eq⟩ := v.value r hr
  have u₀ := r₀.bounds hr
  rw [eq]
  by_cases l : r=0
  · subst r
    have := u₀.lower (le_of_lt h.positive) (le_of_lt z.positive)
    have := p.initial j₀ a y h
    have := mul_le_mul_of_nonneg_left (show c≤1 by have := r₀.unit;have := p.depth;grind)
      (le_of_lt (mul_pos p.bp p.depth))
    have := mul_pos p.ap (mul_pos (mul_pos p.bp p.depth) r₀.last)
    grind
  obtain ⟨ξ,j,e⟩ := DiskProof.positiveRoot hc (mul_pos p.bp (show 0<r by grind))
  have t := p.chartQuiet quiet j e
  obtain ⟨H,w₁,w₂,w₃⟩ := p.safe e₀ j₀ a j e y h t
  obtain ⟨J,k₁,_,k₃⟩ := p.safe e₀ j₀ d j e y z t
  exact wallBill u₀ j p.ap p.bp w₁ k₁ w₂ (decay e₀ _).2 w₃ k₃

/-- Shifting the target from (1-4α)A to (1-3α)A leaves enough room for
an absolute perturbation α²A, without weakening the relative factor 1+α. -/
theorem fineMargin (p : Plan M u B b α D₀ n k) (j₀ : Installed E D₀ n v₀)
    (e₀ : Switch.BM.Exponential E) (r₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (a : 2*b≤X) (d : 2*b≤Y) (y : Brouwer.Box k θ)
    (v : Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ F) :
    Margin (edge u D₀) B k (1+α) ((1-3*α)*(B*b*c)) (α^2*(B*b*c)) θ F := by
  have l := mul_pos (mul_pos p.bp p.depth) r₀.last
  have h := mul_pos p.ap l
  have g := mul_pos p.ap h
  have := mul_le_mul_of_nonneg_right p.tiny (le_of_lt h)
  constructor
  · intro r hr j
    have := wall p j₀ e₀ r₀ a d y v hr j
    grind (ematch := 0)
  intro i hi t
  obtain ⟨r,u,w⟩ := (p.chart j₀ e₀ r₀ a d y v).dip i hi t
  exact ⟨r,u,by grind (ematch := 0)⟩

/-- Smooth the common profile, then tune the whole family. -/
theorem fine (design : Boundary.Design R) (hc : CompleteUnit R)
    (p : Plan M u B b α D₀ n k)
    (sm : 2*b≤1) (unit : b+c=1) (left : 2*b≤X) (right : 2*b≤Y) :
    ∃ w F, design.accepts w ∧ Physical hc b c X Y (2*B) w F ∧ Ridge k (1+α) F := by
  have h := p.depth
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  obtain ⟨v,t⟩ := p.setup hc e
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := route hc h (show b≤c by grind) unit
  have l := mul_pos (Robust.psq p.ap) (mul_pos (mul_pos p.bp p.depth) d.last)
  refine install (U₀:=fun θ => profile B α v θ k)
    (T:=(1-3*α)*(B*b*c)) design d (by grind) (by grind)
    (by have := p.dense;grind) l p.bands (fun _ j => p.segment t hc j (by grind)) ?_ ?_
  · intro θ η d l u
    exact p.lipschitz t u l
  exact fun _ y _ m => fineMargin p t e d left right y m

#print axioms fine
end SoftBarrier
