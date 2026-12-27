import RobustContinuity
import RobustShelf
import RobustRidge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P₀ T₀ V₀ W₀ : R → Jet R}

variable {hc : CompleteUnit R} {Φ : (Nat → R) → R → R}
open Brouwer
namespace Scales
variable (p : Scales k b K q N Z) (d₀ : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
include p d₀

theorem chart (a : 2*b≤X) (m₀ : 2*b≤Y)
    (v : Readout (stack Z N K k θ) X Y K P₀ T₀ V₀ W₀ f) :
    Chart Z K k q (K*b*c) θ f := by
  refine ⟨v.diff,?_,?_⟩
  · intro r hr quiet₀
    obtain ⟨D,j,l,t,u⟩ := p.selectD hc hr
    obtain ⟨_,_,_,_,_,_,h,z,eq⟩ := v.value r hr
    rw [eq]
    exact (d₀.bounds hr).high p.kp j t (p.cliff quiet₀ j l t u a h)
      (p.cliff quiet₀ j l t u m₀ z)
  intro i i₀ y₀
  obtain ⟨r,j,l,t,u⟩ := p.sample i₀
  obtain ⟨_,_,_,_,_,_,h,z,eq⟩ := v.value r (le_of_lt j)
  refine ⟨r,l,?_⟩
  rw [eq]
  exact p.cheap (d₀.bounds (le_of_lt j)) j t u h.positive (p.trough i₀ y₀ a h u)
    z.positive (p.trough i₀ y₀ m₀ z u)

theorem motion (i : 0<X) (j : 0<Y)
    (v : ∀ θ, Box k θ → Readout (stack Z N K k θ) X Y K P₀ T₀ V₀ W₀ (Φ θ)) :
    Moving k Φ := by
  obtain ⟨C,h,bound⟩ := d₀.ceiling
  intro ε a
  let U := C*(X*K+Y*K+2*(X*K)*(Y*K))
  have h₁ := mul_pos i p.kp
  have h₂ := mul_pos j p.kp
  have h₃ := mul_pos h₁ h₂
  have up : 0<U := mul_pos h (by grind)
  refine ⟨U⁻¹*ε,mul_pos (inv_pos_iff.mpr up) a,?_⟩
  intro θ η x y u r hr l
  have s := d₀.delta (v θ x) (v η y) (le_of_lt (mul_pos (inv_pos_iff.mpr up) a))
    (p.lipschitz (le_of_lt (mul_pos (inv_pos_iff.mpr up) a)) u) hr l (bound r hr l)
  apply le_trans s
  change U*(U⁻¹*ε)≤ε
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  exact le_refl _

theorem tuneStack (a : 2*b≤X) (m₀ : 2*b≤Y) :
    ∃ θ f, Box k θ ∧ Ridge k q f ∧
      ∀ r, 0≤r → Mean (fun _ => 1) (stack Z N K k θ) (stack Z N K k θ) b c X Y r (f r) := by
  have h := p.left
  have i : 0<X := by grind
  have j : 0<Y := by grind
  have param (θ : Nat → R) : ∃ f, Box k θ →
      Readout (stack Z N K k θ) X Y K P₀ T₀ V₀ W₀ f ∧
      ∀ r, 0≤r → Mean (fun _ => 1) (stack Z N K k θ) (stack Z N K k θ) b c X Y r (f r) := by
    by_cases l : Box k θ
    · obtain ⟨f,t⟩ := d₀.readout (p.segment hc i l) (p.segment hc j l)
      exact ⟨f,fun _ => t⟩
    exact ⟨fun _ => 0,fun w => False.elim (l w)⟩
  let Φ := fun θ => Classical.choose (param θ)
  have pr (θ : Nat → R) (l : Box k θ) :
      Readout (stack Z N K k θ) X Y K P₀ T₀ V₀ W₀ (Φ θ) :=
    (Classical.choose_spec (param θ) l).1
  obtain ⟨θ,l,z⟩ := p.harvest hc (mul_pos (mul_pos p.kp p.left) d₀.last)
    (fun θ l => p.chart d₀ a m₀ (pr θ l)) (p.motion d₀ i j pr)
  exact ⟨θ,Φ θ,l,z,(Classical.choose_spec (param θ) l).2⟩
end Scales
#print axioms Scales.tuneStack
end Robust
