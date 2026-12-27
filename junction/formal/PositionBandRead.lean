import PositionBandMatch
import PositionBandProfile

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

/-- A continuation at the nominal core scale with endpoint loss below α/4. -/
theorem continuation (p : 0<a) (q : 0<ξ) (ap : 0<α) (e₀ : Exponential E) :
    ∃ S t, 0<t ∧ a+t≤S ∧ t*ξ=1 ∧ 4*E (-(ξ*S))≤α := by
  obtain ⟨t,tp,eq⟩ := splitTol zero_lt_one q
  obtain ⟨s,sp,v⟩ := splitTol (show (0:R)<4 by grind) (mul_pos ap q)
  let S := a+t+s
  have f := mul_pos (mul_pos ap q) p
  have g := mul_pos (mul_pos ap q) tp
  have i : 4≤α*(ξ*S) := by unfold S;grind
  have j := mul_le_mul_of_nonneg_right i (le_of_lt (e₀.pos (-(ξ*S))))
  have m := mul_le_mul_of_nonneg_right (e₀.lower (ξ*S)) (le_of_lt (e₀.pos (-(ξ*S))))
  rw [e₀.inverse] at m
  have l := mul_le_mul_of_nonneg_left m (le_of_lt ap)
  have := mul_pos ap (e₀.pos (-(ξ*S)))
  exact ⟨S,t,tp,by unfold S;grind,by grind,by grind⟩

/-- A single-arm response estimate with explicit floor and center prices. -/
theorem read (p : Plan M u B d α D₀ n k) (ins : Installed E D₀ n v₀)
    (z₀ : Core a B d L K) (e₀ : Exponential E) (y : Brouwer.Box k θ)
    (o : Trace (coat a B K α v₀ k θ) L K r ρ f g)
    (rp : 0<r) (q : 0<ξ) (e : ξ^2=B*r) (work : 1≤8*a*ξ) :
    ∃ H, 0<H ∧ r*ρ=ξ*H ∧
      (Ripple.Quiet u D₀ θ k (2*ξ) → 1-α≤H) ∧
      (∀ i, i<k → θ i=1 → 2*ξ*D₀ i=1 → 1≤α*(a*ξ) → H≤1-120*α) := by
  obtain ⟨S,t,tp,l,u₁,sm⟩ := continuation z₀.pos q p.ap e₀
  have big : 2*d≤S := by have := z₀.deep;grind
  have cp := o.src.complete
  obtain ⟨v⟩ := solverExists (p.segment ins cp y (show 0<S by have := z₀.pos;grind))
  have h := trace v o.rate
  obtain ⟨lo,hi⟩ := sandwich o h z₀.pos q e z₀.fit
    (fun _ j _ => tail p ins z₀ j) z₀.cap work tp l u₁ (fun _ j => core j.2)
  obtain ⟨J,_,_,jr,_,jl,ju⟩ := p.read e₀ ins big q e y h
  obtain ⟨H,hp,he⟩ := splitTol (mul_pos rp o.positive) q
  have t₁ : J≤H := (mul_le_mul_iff_of_pos_left q).mp (by rw [he,←jr];exact lo)
  have t₂ : (a*ξ)*(H-J)≤1 := by rw [jr,←he] at hi;grind
  have cp₁ : 0<2*ξ := by grind
  have ap := p.ap
  have fe := p.error
  refine ⟨H,hp,he.symm,?_,?_⟩
  · intro quiet
    have := mul_le_mul_of_nonneg_left (p.outside e₀ cp₁ y quiet) (le_of_lt ap)
    grind (ematch := 0)
  intro i hi yi knot work'
  have h₁ := mul_le_mul_of_nonneg_left (p.center e₀ cp₁ y hi yi knot) (le_of_lt ap)
  have h₂ := mul_le_mul_of_nonneg_left t₂ (le_of_lt ap)
  have h₃ : H-J≤α := (mul_le_mul_iff_of_pos_left (mul_pos z₀.pos q)).mp (by grind)
  grind (ematch := 0)

#print axioms read

end PositionBand
