import TaperMeasure
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R} {P T V W : R → Jet R}
variable {w₀ w₁ w₂ H₁ H₂ M₀ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ : R}

theorem measured (hc : CompleteUnit R) (hb : 0<b) (hl : 0<c) (u : b+c=1)
    (path : Path b c (kernel hc σ) (kernel hc (regSuffix σ (le_of_lt hb) u)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P T V W)
    (f : Segment w₁ L₁ K) (g : Segment w₂ L₂ K) (p : Solver f) (q : Solver g)
    (mass : B<b*f.mass)
    (east : ∀ r,0≤r → H₁ r=b*(r*p.model.rho r))
    (west : ∀ r,0≤r → H₂ r=b*c*(r*q.model.rho r)) :
    ∃ M : R → R, (∀ r,0≤r → Mean w₀ w₁ w₂ b c L₁ L₂ r (M r)) ∧
      Measured b c B C₀ S₀ Y₀ H₁ H₂ M := by
  let M := Short.val (Short.profile P T V W p.model.X q.model.X)
  refine ⟨M,fun r hr => solution p q hc (le_of_lt hb) hl u path id hr,?_,?_,?_,?_⟩
  · intro r hr; rw [east _ hr]
    exact mul_nonneg (le_of_lt hb) (mul_nonneg hr (p.model.tail hr).nn)
  · intro r hr; rw [west _ hr]
    exact mul_nonneg (le_of_lt (mul_pos hb hl)) (mul_nonneg hr (q.model.tail hr).nn)
  · have a : (p.model.X 0).v=f.mass := p.atZero
    have j : (q.model.X 0).v=g.mass := q.atZero
    have y:=id.mean.growing 0 (le_refl _)
    rw [id.regOrigin hc path.full] at y
    have e := mul_pos hl g.massPositive
    have i:=mul_nonneg (le_of_lt hb) (show 0≤I (I w₀) 1+c*g.mass by grind)
    unfold M
    rw [id.regZero hc path,a,j]
    grind (ematch := 0)
  intro r hr
  rw [east r hr,west r hr]
  exact readMean hl hb id hr p.model.X q.model.X

theorem resize (hc : CompleteUnit R) (hb : 0<b) (hl : 0<c) (u : b+c=1)
    (path : Path b c (kernel hc σ) (kernel hc (regSuffix σ (le_of_lt hb) u)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P T V W)
    (f : Segment w₁ (b⁻¹*L₁) K₀) (g : Segment w₂ (b⁻¹*L₂) K₀)
    (p : Solver f) (q : Solver g)
    (mass : B<f.mass) (amp : (b⁻¹)^2*K₀≤K)
    (east : ∀ r,0≤r → H₁ r=r*p.model.rho r)
    (west : ∀ r,0≤r → H₂ r=c*(r*q.model.rho r)) :
    ∃ w v : R → R, Segment w L₁ K ∧ Segment v L₂ K ∧ ∃ M : R → R,
      (∀ r,0≤r → Mean w₀ w v b c L₁ L₂ r (M r)) ∧
      Measured b c B C₀ S₀ Y₀ H₁ H₂ M := by
  have inv:=Field.mul_inv_cancel (show b≠0 by grind)
  have a : 1≤b⁻¹ := (mul_le_mul_iff_of_pos_left hb).mp (by grind)
  have j:=inv_pos_iff.mpr hb
  have k := physicalSegment f a rfl amp
  have l := physicalSegment g a rfl amp
  obtain ⟨s⟩:=solverExists k
  obtain ⟨t⟩:=solverExists l
  refine ⟨_,_,k,l,measured hc hb hl u path id k l s t ?_ ?_ ?_⟩
  · rw [physicalMass f k j rfl,←Semiring.mul_assoc,inv,Semiring.one_mul]
    exact mass
  · intro r hr
    rw [east _ hr,physicalResponse p s j rfl hr,←Semiring.mul_assoc,inv,Semiring.one_mul]
  intro r hr
  rw [west _ hr,physicalResponse q t j rfl hr]
  rw [show b*c*(b⁻¹*(r*q.model.rho r))=(b*b⁻¹)*(c*(r*q.model.rho r)) by grind,inv,Semiring.one_mul]

#print axioms resize

end Optical.Taper
