import SemigroupError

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

theorem Strong.uniform (a : Strong c b d e U) (D₀ : Frame c b d e r W) :
    Uniform D₀ U := by
  intro M ε m i
  obtain ⟨δ,l,k⟩ := splitTol i (show (0:R)<3 by grind)
  obtain ⟨V,H,J,p,w⟩ := a δ l
  apply initial.enlarge _ _ (p.uniform D₀ M δ m l)
  intro h b₀
  obtain ⟨v,q⟩ := b₀
  refine ⟨v,?_⟩
  intro N t n x y z
  have u := a.reg D₀.comp
  have o := (p.reg D₀.comp).1
  have d := le_of_lt l
  have j := (D₀.walk _ u h v).contract (D₀.walk _ o h v) v d
    (by rw [D₀.start,D₀.start];exact w) n
  exact ((j.chain (q N t n x y z)).chain (D₀.contract N t u o d w).flip).weaken (by grind)

theorem Strong.iter (a : Strong c b d e U) (D₀ : Frame c b d e r W)
    (v : Clock d r h) (i:Nat) : Strong c b d e (D₀.seq U h i) := by
  cases i with
  | zero => rw [D₀.start];exact a
  | succ i =>
    obtain ⟨_,q⟩ := D₀.walk U (a.reg D₀.comp) h v i
    exact regularStep q

theorem Strong.invariant (a : Strong c b d e U) (D₀ : Frame c b d e r W)
    (N:Ultra R) (i : 0≤t) : Strong c b d e (D₀.flow N t U) := by
  intro ε j
  obtain ⟨δ,l,k⟩ := splitTol j (show (0:R)<2 by grind)
  obtain ⟨h,v,w⟩ := initial.exists_one _ (a.uniform D₀ t δ i l)
  have p := v.pos
  obtain ⟨x,y⟩ := tickAt D₀.comp p i
  obtain ⟨V,H,J,q,u⟩ := a.iter D₀ v (tick h t) δ l
  exact ⟨V,H,J,q,((w N t (tick h t) x (by grind) (le_refl _)).flip.chain u).weaken (by grind)⟩

theorem Strong.continuous (a : Strong c b d e U) (D₀ : Frame c b d e r W)
    (m : 0≤M) (i : 0<ε) :
    ∃ δ:R,0<δ ∧ ∀ (N:Ultra R) (s t:R), 0≤s → s≤t → t≤M → t≤s+δ →
        Close c b d e ε (D₀.flow N s U) (D₀.flow N t U) := by
  obtain ⟨δ,l,k⟩ := splitTol i (show (0:R)<2 by grind)
  obtain ⟨h,v,w⟩ := initial.exists_one _ (a.uniform D₀ M δ m l)
  have p := v.pos
  refine ⟨h,p,?_⟩
  intro N s t r u y z
  obtain ⟨x,g⟩ := tickAt D₀.comp p r
  exact ((w N s (tick h s) x (by grind) (le_trans u y)).flip.chain
    (w N t (tick h s) (le_trans x u) (by grind) y)).weaken (by grind)

def Same (c b d e:R) (U V:Arbor.Tree R) :=
  ∀ q:Spot c b d e, q.get U=q.get V

theorem equality (a : ∀ ε:R, 0<ε → Close c b d e ε U V) : Same c b d e U V := by
  intro q
  by_cases p : q.get U<q.get V
  · have := a ((q.get V-q.get U)/2) (by grind) q
    grind
  by_cases p₁ : q.get V<q.get U
  · have := a ((q.get U-q.get V)/2) (by grind) q
    grind
  grind

theorem Strong.identity (a : Strong c b d e U) (D₀ : Frame c b d e r W) (N:Ultra R) :
    Same c b d e (D₀.flow N 0 U) U := by
  apply equality
  intro ε i
  obtain ⟨h,v,w⟩ := initial.exists_one _ (a.uniform D₀ 0 ε (le_refl _) i)
  have := v.pos
  have y := w N 0 0 (by grind) (by grind) (le_refl _)
  rw [D₀.start] at y
  exact y.flip

end Stopped
