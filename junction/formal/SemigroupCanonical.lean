import SemigroupKilled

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

open Tower

/-- Every eventual property of every ultrafilter extending the positive-step
    filter already holds for all sufficiently small positive steps. -/
theorem ordinary {P:R → Prop} (z : ∀ N: Ultra R,N.ev P) : thin P := by
  apply Classical.byContradiction
  intro bad
  let A := fun Q:R → Prop => thin (fun h => ¬P h → Q h)
  have i : Proper A := by
    constructor
    · intro Q a
      apply Classical.byContradiction
      intro v
      apply bad
      apply initial.enlarge _ _ a
      intro h b
      by_cases c : P h
      · exact c
      exact False.elim (v ⟨h,b c⟩)
    · intro X Y u v
      exact initial.enlarge _ _ (initial.pair _ _ u v) (fun _ x k => ⟨x.1 k,x.2 k⟩)
    intro X Y v a
    exact initial.enlarge _ _ v (fun x j k => a x (j k))
  obtain ⟨T,h,p,r⟩:=maximal i (fun t _ u v => mergeProper t u v)
  have d₁ : ∀ Q,thin Q → T Q := fun _ v => p _ (initial.enlarge _ _ v (fun _ a _ => a))
  have d₂ : ∀ Q,T Q ∨ T (fun x => ¬Q x) := by
    intro Q
    by_cases m : T (fun x => ¬ Q x)
    · exact Or.inr m
    let U := fun F : R → Prop => T (fun x => Q x → F x)
    have j : Proper U := by
      constructor
      · intro F a
        apply Classical.byContradiction
        intro k
        exact m (h.enlarge _ _ a (fun x v w => k ⟨x,v w⟩))
      · intro X Y u v
        exact h.enlarge _ _ (h.pair _ _ u v) (fun _ x k => ⟨x.1 k,x.2 k⟩)
      intro X Y v a
      exact h.enlarge _ _ v (fun x n k => a x (n k))
    have l : Sub T U := fun _ b => h.enlarge _ _ b (fun _ x _ => x)
    exact Or.inl (r _ j l _ (d₁ _ ⟨1,zero_lt_one,fun _ _ _ x => x⟩))
  have no : T (fun x => ¬P x) := p _ ⟨1,zero_lt_one,fun _ _ _ x => x⟩
  obtain ⟨_,a,b⟩ := h.exists_one _ (h.pair _ _ no (z ⟨T,h,d₁,d₂⟩))
  exact a b

theorem Frame.unitLe (D₀ D₁ : Frame c b d e r W) (N N₁: Ultra R) (cp : 0<c)
    (p : 0<t) (o:Spot c b d e) :
    o.get (D₀.flow N t (unit R))≤o.get (D₁.flow N₁ t (unit R)) := by
  apply (D₀.mass N cp t p o _).mpr
  intro U u v w
  have q := (u.strong D₀.comp D₀.net.lengths).independent D₀ D₁ N N₁ (le_of_lt p) o
  rw [q]
  exact (D₁.mass N₁ cp t p o _).mp (le_refl _) U u v w

theorem Frame.unitIndependent (D₀ D₁ : Frame c b d e r W) (N N₁: Ultra R)
    (cp : 0<c) (p : 0<t) :
    Same c b d e (D₀.flow N t (unit R)) (D₁.flow N₁ t (unit R)) :=
  fun o => le_antisymm (D₀.unitLe D₁ N N₁ cp p o) (D₁.unitLe D₀ N₁ N cp p o)

theorem Frame.unitOrdinary (D₀ : Frame c b d e r W) (N: Ultra R)
    (cp : 0<c) (p : 0<t) (l : 0<ε) :
    thin (fun h => Close c b d e ε (D₀.seq (unit R) h (tick h t)) (D₀.flow N t (unit R))) := by
  apply ordinary
  intro M₁
  apply expand (D₀.unitLimit M₁ cp p l)
  intro h u o
  rw [D₀.unitIndependent D₀ N M₁ cp p o]
  exact u o

end Stopped
