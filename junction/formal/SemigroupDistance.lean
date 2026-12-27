import SemigroupResolvent

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem bestBound (hc : CompleteUnit R) (p : RegTree c b d e U) (q : RegTree c b d e V) :
    ∃ B,0≤B ∧ Close c b d e B U V ∧ ∀ C,0≤C → Close c b d e C U V → B≤C := by
  obtain ⟨D,v,k⟩ := boundedTree (regMix (-1) p q)
  let S : R → Prop := fun x => x=0 ∨ 0≤x ∧ ∃ z:Spot c b d e,
    x=z.get U-z.get V ∨ x=z.get V-z.get U
  have h (x:R) (m:S x) : 0≤x ∧ x≤D := by
    rcases m with a|⟨w,z,y⟩
    · grind
    have := closed k z;grind
  obtain ⟨B,l,i⟩ := High.boundedLub hc S (Or.inl rfl) v h
  refine ⟨B,l 0 (Or.inl rfl),?_,?_⟩
  · intro a
    rcases (show a.get U≤a.get V ∨ a.get V≤a.get U from le_total) with j|j
    · have := l _ (Or.inr ⟨show 0≤a.get V-a.get U by grind,a,Or.inr rfl⟩)
      grind
    have := l _ (Or.inr ⟨show 0≤a.get U-a.get V by grind,a,Or.inl rfl⟩)
    grind
  intro C y t
  apply i
  intro x g
  rcases g with a|⟨_,z,m⟩
  · grind
  have := t z
  grind

theorem Derivative.inject (p : RegTree c b d e U) (q : RegTree c b d e V)
    (u : Derivative D₀ N U H) (v : Derivative D₀ N V J)
    (same : Same c b d e (mix (-1) U H) (mix (-1) V J)) :
    Same c b d e U V := by
  obtain ⟨B,l,i,k⟩ := bestBound D₀.comp p q
  suffices z : B=0 by
    intro a
    have := i a;grind
  by_cases a : 0<B
  · obtain ⟨δ,j,m⟩ := splitTol a (show (0:R)<4 by grind)
    obtain ⟨t,pt,sm⟩ := initial.pair _ _ (u δ j) (v δ j)
    obtain ⟨x,y⟩ := sm t pt (le_refl _)
    have nn : 0<1+t := by grind
    have g := mul_pos pt j
    obtain ⟨C,f,w⟩ := splitTol (show 0<B+2*t*δ by grind) nn
    have b₀ := D₀.contract N t p q l i
    have b₁ : Close c b d e C U V := by
      intro z
      have r := same z
      have s₁ := x z
      have s₂ := y z
      rw [z.mixAt,z.mixAt] at r
      rw [z.mixAt] at s₁ s₂
      have := b₀ z
      have := congrArg (fun u => t*u) r
      constructor
      · apply (mul_le_mul_iff_of_pos_left nn).mp;grind
      apply (mul_le_mul_iff_of_pos_left nn).mp;grind
    have := mul_le_mul_of_nonneg_left (k C (le_of_lt f) b₁) (le_of_lt nn)
    have := congrArg (fun z => t*z) m
    grind
  grind

end Stopped
