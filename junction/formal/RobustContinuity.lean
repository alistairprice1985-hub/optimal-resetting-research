import RobustFactors
import RobustArm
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


structure Readout (w : R → R) (X Y K : R) (P T V W : R → Jet R)
    (f : R → R) : Prop where
  diff : ∃ g, Short.D f g
  value : ∀ r, 0≤r → ∃ ρ σ f₁ g₁ f₂ g₂, Trace w X K r ρ f₁ g₁ ∧
    Trace w Y K r σ f₂ g₂ ∧ f r=bill r (P r).v (T r).v (V r).v (W r).v ρ σ

variable {hc : CompleteUnit R}
theorem Route.readout (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (i : Segment w X K) (j₀ : Segment w Y K) :
    ∃ f, Readout w X Y K P₀ T₀ V₀ W₀ f ∧
      ∀ r, 0≤r → Mean (fun _ => 1) w w b c X Y r (f r) := by
  obtain ⟨x⟩ := solverExists i
  obtain ⟨y⟩ := solverExists j₀
  have z := p.match₀.factors
  have d := Short.Curve.mean p.match₀.mean.toCurve z.s.toCurve z.v.toCurve z.w.toCurve
    x.model.smooth y.model.smooth
  refine ⟨Short.val (Short.profile P₀ T₀ V₀ W₀ x.model.X y.model.X),
    ⟨⟨_,d.diff⟩,?_⟩, fun _ l => solution x y hc (le_of_lt p.first) p.last p.unit p.path p.match₀ l⟩
  intro r l
  exact ⟨_,_,_,_,_,_,trace x l,trace y l,rfl⟩

theorem deltaBill (j₀ : Bounds b c r P S V W) (u : r≤1)
    (s₀ : S≤C) (v₀ : V≤C) (w₀ : W≤C)
    (x₀ : 0≤X) (y₀ : 0≤Y) (d₀ : 0≤δ) (p : 0≤x) (i : x≤X) (l : 0≤σ) (t₀ : σ≤Y)
    (a : ρ-x≤X*δ) (d₁ : σ-y≤Y*δ) :
    bill r P S V W ρ σ-bill r P S V W x y ≤ C*(X+Y+2*X*Y)*δ := by
  have sn : 0≤S := le_trans zero_le_one j₀.path
  have cp := lt_of_lt_of_le j₀.left j₀.middle
  have vn := le_trans (le_of_lt cp) j₀.bend
  have wn := le_trans (le_of_lt (mul_pos j₀.left cp)) j₀.cross
  have j := le_trans (mul_le_mul_of_nonneg_left a sn)
    (mul_le_mul_of_nonneg_right s₀ (mul_nonneg x₀ d₀))
  have z := le_trans (mul_le_mul_of_nonneg_left d₁ vn)
    (mul_le_mul_of_nonneg_right v₀ (mul_nonneg y₀ d₀))
  have w := mul_nonneg wn j₀.rate
  have e : W*r≤C := by have := mul_le_mul_of_nonneg_left u wn;grind
  have v := le_trans (mul_le_mul_of_nonneg_left a (mul_nonneg w l))
    (mul_le_mul_of_nonneg_right (mul w l e t₀) (mul_nonneg x₀ d₀))
  have m₀ := le_trans (mul_le_mul_of_nonneg_left d₁ (mul_nonneg w p))
    (mul_le_mul_of_nonneg_right (mul w p e i) (mul_nonneg y₀ d₀))
  unfold bill;grind

theorem Route.delta (p : Route hc b c C₀ S₀ X₀ Y₀ P₀ T₀ V₀ W₀)
    (a : Readout w X Y K P₀ T₀ V₀ W₀ f) (v : Readout U X Y K P₀ T₀ V₀ W₀ g)
    (j₀ : 0≤δ) (l : ∀ x, w x-U x≤K*δ)
    (h : 0≤r) (m₀ : r≤1)
    (z : (T₀ r).v≤C ∧ (V₀ r).v≤C ∧ (W₀ r).v≤C) :
    f r-g r≤C*(X*K+Y*K+2*(X*K)*(Y*K))*δ := by
  obtain ⟨ρ,σ,_,_,_,_,i,j,v₀⟩ := a.value r h
  obtain ⟨x,y,_,_,_,_,d,e₀,w₀⟩ := v.value r h
  have k₀ := i.src.bound
  rw [v₀,w₀]
  apply deltaBill (p.bounds h) m₀ z.1 z.2.1 z.2.2
    (le_of_lt (mul_pos i.src.len k₀)) (le_of_lt (mul_pos j.src.len k₀))
    j₀ (le_of_lt d.positive) d.size (le_of_lt j.positive) j.size
  · have := i.stability d (mul_nonneg (le_of_lt k₀) j₀) (fun x _ => l x)
    rw [Semiring.mul_assoc];exact this
  · have := j.stability e₀ (mul_nonneg (le_of_lt k₀) j₀) (fun x _ => l x)
    rw [Semiring.mul_assoc];exact this

#print axioms Route.delta
#print axioms Route.readout
end Robust
