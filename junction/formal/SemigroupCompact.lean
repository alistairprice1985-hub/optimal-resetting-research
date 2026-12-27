import SemigroupCanonical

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
theorem Strong.flexibleRange (p : Strong c b d e U) (D₀ : Frame c b d e r W)
    (i : 0≤M) (j : 0<ε) :
    thin (fun h => Clock d r h ∧ ∀ (N:Ultra R) (t:R) (n:Nat), 0≤t → t≤M →
      (n:R)*h≤t+h → t≤(n:R)*h+h →
      Close c b d e ε (D₀.seq U h n) (D₀.flow N t U)) := by
  obtain ⟨δ,a,k⟩ := splitTol j (show (0:R)<2 by grind)
  have b₀ : 0≤M+1 := by grind
  obtain ⟨d₁,l,q⟩ := p.continuous D₀ b₀ a
  have g : thin (fun h => h≤d₁ ∧ h≤1) :=
    initial.pair _ _ ⟨d₁,l,fun _ _ w => w⟩ ⟨1,zero_lt_one,fun _ _ w => w⟩
  apply initial.enlarge _ _ (initial.pair _ _ (p.uniform D₀ _ δ b₀ a) g)
  rintro h ⟨⟨v,w⟩,x,y⟩
  refine ⟨v,?_⟩
  intro N t n tp tm t₁ t₂
  have := v.pos
  by_cases z : (n:R)*h≤t
  · exact (w N t n z (by grind) (by grind)).weaken (by grind)
  have d := q N t ((n:R)*h) tp (by grind) (by grind) (by grind)
  exact ((w N _ n (le_refl _) (by grind) (by grind)).chain d.flip).weaken (by grind)


theorem Frame.compactPositive (D₀ : Frame c b d e r W) (N:Ultra R)
    (cp : 0<c) (i : 0<s) (m : 0≤M) (l : 0<ε) :
    thin (fun h => ∀ t:R, s≤t → t≤M →
      Close c b d e ε (D₀.seq (unit R) h (tick h t)) (D₀.flow N t (unit R))) := by
  obtain ⟨δ,k,y⟩ := splitTol l (show (0:R)<2 by grind)
  have o := D₀.unitStrong N cp i
  apply initial.enlarge _ _ (initial.pair _ _
    (o.flexibleRange D₀ m k) (D₀.unitOrdinary N cp i k))
  rintro h ⟨⟨v,q⟩,p⟩ t j b₁
  have u := v.pos
  have x := tickAt D₀.comp u (le_of_lt i)
  have z := tickAt D₀.comp u (le_trans (le_of_lt i) j)
  let a := tick h s
  let n := tick h t-a
  have g : a+n=tick h t := Nat.add_sub_of_le (x.mono z u j)
  have r₁ : ((tick h t):R)*h=(a:R)*h+(n:R)*h := by
    rw [←g,Semiring.natCast_add];grind
  have f := (trackAdvance (D₀.walk _ (unitReg _ _ _ _) _ v) a).contract
    (D₀.walk _ (o.reg D₀.comp) _ v) v (le_of_lt k)
    (by rw [D₀.start];exact p) n
  rw [g] at f
  change AtStep h s a at x
  unfold AtStep at x z
  have tp : 0≤t-s := by grind
  have e₁ := q N (t-s) n tp (by grind) (by grind) (by grind)
  intro q₀
  have eq := D₀.unitCompose N cp i tp q₀
  rw [show s+(t-s)=t by grind] at eq
  rw [eq]
  exact ((f.chain e₁).weaken (show δ+δ≤ε by grind)) q₀

#print axioms Frame.compactPositive
end Stopped
