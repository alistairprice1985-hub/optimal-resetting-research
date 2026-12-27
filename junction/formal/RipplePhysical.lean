import RippleChart
import RobustNested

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

open Robust Arbor Prism.JunctionLink
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}
variable {Φ : (Nat → R) → R → R}

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

variable (j₀ : Installed E D₀ n v₀) (d₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
include j₀ d₀
theorem motion (i : 0<X) (j : 0<Y)
    (v : ∀ θ, Brouwer.Box k θ → Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ (Φ θ)) :
    Moving k Φ := by
  obtain ⟨C,h,bound⟩ := d₀.ceiling
  intro ε a
  let U := C*(X*(2*B)+Y*(2*B)+2*(X*(2*B))*(Y*(2*B)))
  have h₁ := mul_pos i (show 0<2*B by have := p.bp;grind)
  have h₂ := mul_pos j (show 0<2*B by have := p.bp;grind)
  have h₃ := mul_pos h₁ h₂
  have up : 0<U := mul_pos h (by grind)
  refine ⟨U⁻¹*ε,mul_pos (inv_pos_iff.mpr up) a,?_⟩
  intro θ η x y u r hr l
  have s := d₀.delta (v θ x) (v η y) (le_of_lt (mul_pos (inv_pos_iff.mpr up) a))
    (p.lipschitz j₀ u (le_of_lt (mul_pos (inv_pos_iff.mpr up) a))) hr l (bound r hr l)
  apply le_trans s
  change U*(U⁻¹*ε)≤ε
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  exact le_refl _

variable (e₀ : Exponential E)
include e₀
theorem tuneStack (a : 2*b≤X) (m₀ : 2*b≤Y) :
    ∃ θ f, Brouwer.Box k θ ∧ Ridge k (1+α) f ∧
      ∀ r, 0≤r → Mean (fun _ => 1) (profile B α v₀ θ k) (profile B α v₀ θ k) b c X Y r (f r) := by
  have h := p.depth
  have i : 0<X := by grind
  have j : 0<Y := by grind
  have param (θ : Nat → R) : ∃ f, Brouwer.Box k θ →
      Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ f ∧
      ∀ r, 0≤r → Mean (fun _ => 1) (profile B α v₀ θ k) (profile B α v₀ θ k) b c X Y r (f r) := by
    by_cases l : Brouwer.Box k θ
    · obtain ⟨f,t⟩ := d₀.readout (p.segment j₀ hc l i) (p.segment j₀ hc l j)
      exact ⟨f,fun _ => t⟩
    exact ⟨fun _ => 0,fun w => False.elim (l w)⟩
  let Φ := fun θ => Classical.choose (param θ)
  have pr (θ : Nat → R) (l : Brouwer.Box k θ) :
      Readout (profile B α v₀ θ k) X Y (2*B) P₀ T₀ V₀ W₀ (Φ θ) :=
    (Classical.choose_spec (param θ) l).1
  have c₁ := fun θ l => p.chart j₀ e₀ d₀ a m₀ l (pr θ l)
  obtain ⟨θ,l,z⟩ := p.bands.tune hc c₁ (p.motion j₀ d₀ i j pr)
  exact ⟨θ,Φ θ,l,p.bands.ridge (c₁ θ l) z,(Classical.choose_spec (param θ) l).2⟩

omit j₀ d₀ e₀ in
theorem construct (hc : CompleteUnit R) (sm : 2*b≤1) (unit : b+c=1)
    (left : 2*b≤X) (right : 2*b≤Y) :
    ∃ w F, Physical hc b c X Y (2*B) w F ∧ Ridge k (1+α) F := by
  have h := p.depth
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  obtain ⟨v,t⟩ := p.setup hc e
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := route hc h (show b≤c by grind) unit
  obtain ⟨θ,F,y,r,m⟩ := p.tuneStack t d e left right
  have i := p.segment t hc y (show 0<X by grind)
  have u := p.segment t hc y (show 0<Y by grind)
  have z : Medium (fun _ => 1) (profile B α v θ k) (profile B α v θ k)
      b c X Y (2*B) :=
    ⟨⟨unitDensity,i.speed,u.speed⟩,⟨fun _ _ => by have := p.dense;grind,i.upper,u.upper⟩,
      le_of_lt h,d.last,unit,le_of_lt i.len,le_of_lt u.len⟩
  exact ⟨_,F,⟨z,ofSpatial hc z m⟩,r⟩

end Plan
#print axioms Plan.construct
end Ripple

