import SemigroupNet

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

theorem Strong.flexible (p : Strong c b d e U) (D₀ : Frame c b d e r W)
    (i : 0≤t) (j : 0<ε) :
    thin (fun h => Clock d r h ∧ ∀ (N:Ultra R) (n:Nat),
      (n:R)*h≤t+h → t≤(n:R)*h+h →
      Close c b d e ε (D₀.seq U h n) (D₀.flow N t U)) := by
  obtain ⟨δ,a,k⟩ := splitTol j (show (0:R)<2 by grind)
  have b₀ : 0≤t+1 := by grind
  obtain ⟨d₁,l,q⟩ := p.continuous D₀ b₀ a
  have g : thin (fun h => h≤d₁ ∧ h≤1) :=
    initial.pair _ _ ⟨d₁,l,fun _ _ w => w⟩ ⟨1,zero_lt_one,fun _ _ w => w⟩
  apply initial.enlarge _ _ (initial.pair _ _ (p.uniform D₀ _ δ b₀ a) g)
  rintro h ⟨⟨v,w⟩,x,y⟩
  refine ⟨v,?_⟩
  intro N n t₁ t₂
  have := v.pos
  by_cases z : (n:R)*h≤t
  · exact (w N t n z (by grind) (by grind)).weaken (by grind)
  have d := q N t ((n:R)*h) i (by grind) (by grind) (by grind)
  exact ((w N _ n (le_refl _) (by grind) (by grind)).chain d.flip).weaken (by grind)

theorem Frame.unitCompose (D₀ : Frame c b d e r W) (N:Ultra R)
    (cp : 0<c) (i : 0<s) (j : 0≤t) :
    Same c b d e (D₀.flow N (s+t) (unit R)) (D₀.flow N t (D₀.flow N s (unit R))) := by
  have o := D₀.unitStrong N cp i
  have m : 0<s+t := by grind
  apply equality
  intro ε p
  obtain ⟨δ,l,k⟩ := splitTol p (show (0:R)<3 by grind)
  obtain ⟨h,⟨v,q⟩,b₁,b₂⟩ := often (both (N.small _ (o.flexible D₀ j l))
    (both (D₀.unitLimit N cp i l) (D₀.unitLimit N cp m l)))
  have u := v.pos
  have x := tickAt D₀.comp u (le_of_lt i)
  have y := tickAt D₀.comp u (le_of_lt m)
  let a := tick h s
  let n := tick h (s+t)-a
  have z : a+n=tick h (s+t) := Nat.add_sub_of_le (x.mono y u (by grind))
  have r₁ : ((tick h (s+t)):R)*h=(a:R)*h+(n:R)*h := by
    rw [←z,Semiring.natCast_add];grind
  have f := (trackAdvance (D₀.walk _ (unitReg _ _ _ _) _ v) a).contract
    (D₀.walk _ (o.reg D₀.comp) _ v) v (le_of_lt l)
    (by rw [D₀.start];exact b₁) n
  rw [z] at f
  change AtStep h s a at x
  unfold AtStep at x y
  exact ((b₂.flip.chain f).chain (q N n (by grind) (by grind))).weaken (by grind)

end Stopped
