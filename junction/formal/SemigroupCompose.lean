import SemigroupUniform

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

theorem trackAdvance (p : Track c b d e s r W P) (k:Nat) :
    Track c b d e s r W (fun n => P (k+n)) := fun n => p (k+n)

theorem Strong.compose (a : Strong c b d e U) (D₀ : Frame c b d e r W)
    (N:Ultra R) (i : 0≤s) (j : 0≤t) :
    Same c b d e (D₀.flow N (s+t) U) (D₀.flow N t (D₀.flow N s U)) := by
  let V := D₀.flow N s U
  have o := a.invariant D₀ N i
  have m : 0≤s+t := by grind
  apply equality
  intro ε p
  obtain ⟨δ,l,k⟩ := splitTol p (show (0:R)<3 by grind)
  obtain ⟨h,⟨v,q⟩,_,w⟩ := initial.exists_one _
    (initial.pair _ _ (a.uniform D₀ (s+t) δ m l) (o.uniform D₀ t δ j l))
  have u := v.pos
  obtain ⟨x,y⟩ := tickAt D₀.comp u i
  obtain ⟨g,z⟩ := tickAt D₀.comp u j
  have b₀ := q N s (tick h s) x (by grind) (by grind)
  have b₁ := w N t (tick h t) g (by grind) (le_refl _)
  have b₂ := q N (s+t) (tick h s+tick h t)
    (by rw [Semiring.natCast_add];grind) (by rw [Semiring.natCast_add];grind) (le_refl _)
  have f := (trackAdvance (D₀.walk _ (a.reg D₀.comp) _ v) (tick h s)).contract
    (D₀.walk _ (o.reg D₀.comp) _ v) v (le_of_lt l)
    (by rw [D₀.start];exact b₀) (tick h t)
  exact ((b₂.flip.chain f).chain b₁).weaken (by grind)

theorem Strong.independent (a : Strong c b d e U) (D₀ D₁ : Frame c b d e r W)
    (N M₁: Ultra R) (i : 0≤t) :
    Same c b d e (D₀.flow N t U) (D₁.flow M₁ t U) := by
  apply equality
  intro ε p
  obtain ⟨δ,l,k⟩ := splitTol p (show (0:R)<2 by grind)
  obtain ⟨h,⟨v,q⟩,_,w⟩ := initial.exists_one _
    (initial.pair _ _ (a.uniform D₀ t δ i l) (a.uniform D₁ t δ i l))
  have u := v.pos
  obtain ⟨x,y⟩ := tickAt D₀.comp u i
  have b₀ := q N t (tick h t) x (by grind) (le_refl _)
  have b₁ := w M₁ t (tick h t) x (by grind) (le_refl _)
  have f := (D₀.walk _ (a.reg D₀.comp) _ v).contract
    (D₁.walk _ (a.reg D₁.comp) _ v) v (le_refl 0)
    (identical (by rw [D₀.start,D₁.start]) (le_refl 0)) (tick h t)
  exact ((b₀.flip.chain f).chain b₁).weaken (by grind)

theorem Frame.flowPositive (D₀ : Frame c b d e r W) (N : Ultra R) (t:R)
    (a : RegTree c b d e U) (j : Each c b d e U) : Each c b d e (D₀.flow N t U) := by
  have u (q:Spot c b d e) : 0≤q.get (D₀.flow N t U) := by
    apply (Lim.const N 0).le (D₀.flowLim N t a q)
    apply D₀.event
    intro h v
    obtain ⟨o,l,k,w⟩ := (D₀.walk _ a _ v).pos v.hc v.base v.charge v.cap v.inv
      (by rw [D₀.start];exact j) (tick h t)
    cases q with
    | trunk x p => exact o x p
    | bridge x p => exact l x p
    | back x p => exact k x p
    | side x p => exact w x p
  exact ⟨fun x p => u (.trunk x p),fun x p => u (.bridge x p),
    fun x p => u (.back x p),fun x p => u (.side x p)⟩

theorem Frame.linear (D₀ : Frame c b d e r W) (N : Ultra R) (t a:R)
    (p : RegTree c b d e U) (q : RegTree c b d e V) :
    Same c b d e (D₀.flow N t (mix a U V)) (mix a (D₀.flow N t U) (D₀.flow N t V)) := by
  have m : RegTree c b d e (mix a U V) :=
    ⟨p.trunk.add (q.trunk.scale a),p.bridge.add (q.bridge.scale a),
     p.back.add (q.back.scale a),p.side.add (q.side.scale a)⟩
  intro z
  rw [z.mixAt]
  apply (D₀.flowLim N t m z).equal ((D₀.flowLim N t p z).add
    ((Lim.const N a).mul (D₀.flowLim N t q z)))
  apply D₀.event
  intro h v
  have x := (D₀.walk _ m _ v).contract ((D₀.walk _ p _ v).mixIn (D₀.walk _ q _ v) D₀.comp a)
    v (le_refl 0) (identical (by rw [D₀.start,D₀.start,D₀.start]) (le_refl 0))
    (tick h t) z
  rw [z.mixAt] at x
  grind

#print axioms Strong.compose
end Stopped
