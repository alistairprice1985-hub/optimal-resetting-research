import JunctionLinkCurve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}


theorem withResponse (hc : CompleteUnit R) (l : 0≤L) (q : Density L ρ)
    (u : ∀ x,Inside L x → ρ x≤K) :
    ∃ X,EndData L ρ X ∧ Response X ∧ (L=0 → 0≤(X 0).v+12*(X 0).d) := by
  by_cases e : L=0
  · subst L
    have cv : Curve (fun _ => High.zeroJ R) := ⟨D.const 0,D.const 0⟩
    refine ⟨fun _ => High.zeroJ R,⟨cv,fun _ _ => le_refl _,
      fun x => pointLeaf hc ρ 0 1 x,?_,?_⟩,⟨cv,?_⟩,?_⟩
    · intro r _ x
      rw [show r*(High.zeroJ R).v*x=0 by unfold High.zeroJ; dsimp; grind]
      exact pointLeaf hc ρ _ _ _
    · rintro r _ y ⟨_,_,_,_,a,b⟩; grind
    · intro r hr;constructor <;> unfold High.zeroJ <;> dsimp <;> grind
    · intro _;unfold High.zeroJ;dsimp;grind
  have p : Short.RI.Segment ρ L K := ⟨hc,by grind,q,u⟩
  obtain ⟨d⟩ := solverExists p
  refine ⟨d.model.X,⟨d.model.smooth,fun _ h => (d.model.response.tail _ h).nn,
    ?_,fun _ h x => d.leaf h x,fun _ h _ z => Solver.noFlux p h z⟩,d.model.response,fun v=>False.elim (e v)⟩
  intro x
  have j : (d.model.X 0).v=p.mass := d.atZero
  rw [j]; exact leafZero _ _

theorem absent (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (cut : d=0 ∨ e=0) :
    ∃ F,Unimodal F ∧ ∀ r,0≤r → Mean w₀ w₁ w₂ b c d e r (val F r) := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g.lengths
  obtain ⟨s,h₁,h₂⟩ := g.floor
  obtain ⟨X,p,v₁,q₁⟩ := withResponse hc l₁ h₁ g.ceiling.2.1
  obtain ⟨Y,q,v₂,q₂⟩ := withResponse hc l₂ h₂ g.ceiling.2.2
  obtain ⟨C,S,A,B,P,T,V,W,path₀,z⟩ := regPath hc s hb hl unit
  have v := z.factors
  refine ⟨profile P T V W X Y,?_,fun _ hr=>solution p q hc hb hl unit path₀ z hr⟩
  rcases cut with h|h
  · exact criterion hc z.mean v.s v.v v.w v.vpos v₁ v₂ (q₁ h)
  rw [show profile P T V W X Y=profile P V T W Y X from funext (fun r=>Short.swap r _ _ _ _ _ _)]
  exact criterion hc z.mean v.v v.s v.w v.spos v₂ v₁ (q₂ h)

#print axioms absent
end JunctionLink
end Prism
