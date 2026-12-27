import PositionBandTrace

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

/-- The perturbation is compactly supported in the core. The remaining
    length is filled at the allowed cap before global smoothing. -/
noncomputable def coat (a B K α : R) (v₀ : Nat → R → R) (k : Nat) (θ : Nat → R) (x : R) :=
  profile B α v₀ θ k x + (K-B)*stepAt a x

theorem core (l : x≤a) : coat a B K α v₀ k θ x=profile B α v₀ θ k x := by
  unfold coat stepAt
  rw [if_neg (by grind)]
  grind

structure Core (a B d L K : R) : Prop where
  pos : 0<a
  fit : 4*a≤L
  deep : 2*d≤a
  cap : 256*B≤K

variable (p : Plan M u B d α D₀ n k) (ins : Installed E D₀ n v₀) (z₀ : Core a B d L K)
include p ins z₀

theorem tail (l : a<x) : coat a B K α v₀ k θ x=K := by
  have v₁ (i : Nat) : v₀ i x=0 := by
    have h := mul_le_mul_of_nonneg_left (p.descend (Nat.zero_le i))
      (le_of_lt (span_pos R (4*2^n)))
    exact (ins i).late x (lt_of_le_of_lt (le_trans h (le_trans p.extent z₀.deep)) l)
  have s (m:Nat) : mix v₀ θ m x=0 := by
    induction m with
    | zero => unfold mix;rw [Moments.partialSum]
    | succ m ih =>
      unfold mix at *
      rw [Moments.partialSum,v₁,ih];grind
  unfold coat profile perturb stepAt
  rw [if_pos l,s]
  grind

theorem segment (hc : CompleteUnit R) (h : Brouwer.Box k θ) :
    Segment (coat a B K α v₀ k θ) L K := by
  have lp : 0<L := by have := z₀.pos;have := z₀.fit;grind
  have q : Reg L (coat a B K α v₀ k θ) :=
    ((p.segment ins hc h lp).speed.variation).add (ofBV (scaleBV _ (stepBV L _)))
  have hit (x : R) (i : Inside L x) : 1≤coat a B K α v₀ k θ x ∧ coat a B K α v₀ k θ x≤K := by
    have := p.dense
    have := z₀.cap
    by_cases l : x≤a
    · rw [core l]
      have t := p.segment ins hc h lp
      have := t.speed.floor x i
      have := t.upper x i
      grind
    rw [tail p ins z₀ (show a<x by grind)]
    grind
  exact ⟨hc,lp,⟨q,fun x i => (hit x i).1⟩,fun x i => (hit x i).2⟩

theorem lip : SoftBarrier.Lipschitz k K (coat a B K α v₀ k) := by
  intro θ φ h l e x
  have := p.lipschitz ins e l x
  have := mul_le_mul_of_nonneg_right (show 2*B≤K by have := p.dense;have := z₀.cap;grind) l
  unfold coat
  grind

theorem reserve (o : Trace (coat a B K α v₀ k θ) L K r ρ f g) :
    K*a≤5*ρ ∨ 1≤5*r*a*ρ :=
  Position.reservoir o z₀.pos z₀.fit
    (fun _ i _ => tail p ins z₀ (by have := z₀.pos;grind))

#print axioms segment

end PositionBand
