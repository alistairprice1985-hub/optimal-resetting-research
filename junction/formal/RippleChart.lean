import RippleLevels
import RippleBills
import RippleTune
import RobustContinuity

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

open Robust
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {f₀ g₀ : R → R}

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

variable (j₀ : Installed E D₀ n v₀)
include j₀

theorem initial (l : 2*b≤L) (y : Brouwer.Box k θ)
    (v : Robust.Trace (profile B α v₀ θ k) L (2*B) 0 ρ f₀ g₀) : B*b≤ρ := by
  have h := v.src.complete
  have t := v.src.len
  have r := (v.dG.scale h 2).increment h (le_refl 0) (le_of_lt t) (le_refl _)
    (x:= -(4*B)) (y:= -B) (by
      intro x a d
      have z : Inside L x := ⟨a,d⟩
      have := v.fRange z
      rw [show f₀ x=1 by grind]
      have := v.src.upper x z
      have := p.bounded j₀ y x
      have := p.errcap
      have := mul_le_mul_of_nonneg_left (show 1≤2*(1+perturb α v₀ θ k x) by grind) (le_of_lt p.bp)
      unfold profile at *;grind)
  rw [v.g0,v.gL] at r
  have := mul_le_mul_of_nonneg_left l (le_of_lt p.bp)
  grind

variable (e₀ : Exponential E) (r₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
include e₀ r₀

theorem chart (a : 2*b≤X) (d : 2*b≤Y) (y : Brouwer.Box k θ)
    (v : Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ F) :
    Surface (edge u D₀) B k (1+α) ((1-4*α)*(B*b*c)) θ F := by
  refine ⟨v.diff,?_,?_⟩
  · intro r hr quiet
    obtain ⟨ρ,σ,_,_,_,_,h,z,eq⟩ := v.value r hr
    have u₀ := r₀.bounds hr
    have q := mul_pos (mul_pos p.bp p.depth) r₀.last
    suffices t : (1-2*α)*(B*b*c)≤F r by
      have := mul_pos p.ap q
      have := mul_pos (mul_pos p.ap p.ap) q
      grind
    rw [eq]
    by_cases l : r=0
    · subst r
      have := u₀.lower (le_of_lt h.positive) (le_of_lt z.positive)
      have := p.initial j₀ a y h
      have := mul_le_mul_of_nonneg_left (show c≤1 by have := r₀.unit;have := p.depth;grind)
        (le_of_lt (mul_pos p.bp p.depth))
      have := mul_pos p.ap q
      grind
    obtain ⟨ξ,j,e⟩ := DiskProof.positiveRoot hc (mul_pos p.bp (show 0<r by grind))
    have t := p.chartQuiet quiet j e
    obtain ⟨H,w₁,w₂,w₃⟩ := p.safe e₀ j₀ a j e y h t
    obtain ⟨J,k₁,_,k₃⟩ := p.safe e₀ j₀ d j e y z t
    exact wallBill u₀ j p.ap p.bp w₁ k₁ w₂ (decay e₀ _).2 w₃ k₃
  intro i hi θ₀
  obtain ⟨r,ξ,l,m,j,h,o,a₀,d₀⟩ := p.sample hc hi
  obtain ⟨ρ,σ,_,_,_,_,h₁,h₂,eq⟩ := v.value r (le_of_lt m)
  obtain ⟨H,w₁,w₂,w₃,w₄⟩ := p.discount e₀ j₀ a h o y h₁ hi θ₀ a₀ d₀
  obtain ⟨J,k₁,_,k₃,k₄⟩ := p.discount e₀ j₀ d h o y h₂ hi θ₀ a₀ d₀
  refine ⟨r,l,?_⟩
  rw [eq]
  exact dipBill (r₀.bounds (le_of_lt m)) (sharp r₀ (le_of_lt m) (by have := p.tiny;grind))
    h p.ap p.tiny p.dense w₁ k₁ w₂ w₃ w₄ k₃ k₄ o d₀ m j

end Plan
end Ripple

