import PositionBandRead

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

/-- Both arms use this dimensionless grid, with their own physical scale. -/
def dilate (a : R) (D₀ : Nat → R) (i : Nat) := a*D₀ i

theorem rescale (p : Plan M u T d α D₀ n k) (ap : 0<a) (big : 2≤B) (size : B*a^2=T) :
    Plan M u B (a*d) α (dilate a D₀) n k := by
  refine ⟨⟨p.toSpacing,p.width,fun i => mul_pos ap (p.pos i),?_⟩,
    p.ap,p.tiny,p.error,big,mul_pos ap p.depth,?_,?_,?_⟩
  · intro i
    unfold dilate
    rw [p.step i];grind
  · have := mul_le_mul_of_nonneg_left p.start (le_of_lt ap)
    unfold dilate;grind
  · have := mul_le_mul_of_nonneg_left p.extent (le_of_lt ap)
    unfold dilate;grind
  have h := p.stop
  rw [←size] at h
  unfold dilate;grind

/-- Data used to match a physical arm to the nominal grid. -/
structure Arm (a B L K b d T : R) : Prop extends Core a B (a*d) L K where
  enough : 2≤B
  unit : B*a^2=T
  small : 4*a≤b
  cost : 10^6*T≤K*a^2

theorem makeArm (p : 0<a) (fit : 4*a≤L) (small : 4*a≤b) (bu : b≤1)
    (du : 2*d≤1) (tp : 2≤T) (cash : 10^6*T≤K*a^2) :
    ∃ B, Arm a B L K b d T := by
  have ap := Robust.psq p
  obtain ⟨B,bp,eq⟩ := splitTol (show 0<T by grind) ap
  have q := mul_le_mul_of_nonneg_left du (le_of_lt p)
  have h : 256*B≤K := by
    apply (mul_le_mul_iff_of_pos_right ap).mp
    grind
  have u := Robust.square (le_of_lt p) (show a≤1 by grind)
  have i := mul_le_mul_of_nonneg_left u (le_of_lt bp)
  exact ⟨B,⟨p,fit,by grind,h⟩,by grind,by grind,small,cash⟩

variable (p : Plan M u T d α D₀ n k) (z₀ : Arm a B L K b d T)
include p z₀

theorem mapped :
    Plan M u B (a*d) α (dilate a D₀) n k :=
  rescale p z₀.pos z₀.enough z₀.unit

theorem load (ins : Installed E (dilate a D₀) n v₀) (e₀ : Exponential E)
    (y : Brouwer.Box k θ) (o : Trace (coat a B K α v₀ k θ) L K r ρ f g)
    (rp : 0<r) (yp : 0<η) (e : η^2=T*r) (work : 1≤8*η) :
    ∃ H,0<H ∧ a*(r*ρ)=η*H ∧
      (Ripple.Quiet u D₀ θ k (2*η) → 1-α≤H) ∧
      (∀ i,i<k → θ i=1 → 2*η*D₀ i=1 → 1≤α*η → H≤1-120*α) := by
  obtain ⟨ξ,xp,q⟩ := splitTol yp z₀.pos
  have eq : ξ^2=B*r := by
    rw [←q,←z₀.unit,pow_mul_base,show a^2*ξ^2=ξ^2*a^2 by grind,
        show B*a^2*r=B*r*a^2 by grind] at e
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right (Robust.psq z₀.pos)).mp
    · rw [e];exact le_refl _
    · rw [e];exact le_refl _
  obtain ⟨H,hp,h,w,t⟩ := read (mapped p z₀) ins z₀.toCore e₀ y o rp xp eq (by grind)
  refine ⟨H,hp,by rw [h,←q];grind,?_,?_⟩
  · intro quiet
    apply w
    intro i l
    rw [show 2*ξ*dilate a D₀ i=2*η*D₀ i by unfold dilate;rw [←q];grind]
    exact quiet i l
  intro i l j m v
  apply t i l j _ (by rw [q];exact v)
  unfold dilate
  rw [←q] at m
  grind

#print axioms load

end PositionBand
