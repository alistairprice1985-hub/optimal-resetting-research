import SemigroupCross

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

def Strong (c b d e:R) (U : Arbor.Tree R) :=
  ∀ ε:R, 0<ε → ∃ V H J, Shape c b d e V H J ∧ Close c b d e ε U V

theorem byClosure (a : ∀ ε:R, 0<ε → ∃ g, Reg L g ∧ within L ε (pair (-1) f g)) :
    Reg L f := by
  intro ε p
  obtain ⟨δ,i,j⟩ := splitTol p (show (0:R)<3 by grind)
  obtain ⟨g,t,h⟩ := a δ i
  obtain ⟨F,k⟩ := t δ i
  refine ⟨F,k.inc,?_⟩
  intro x y u v w
  have e := h x ⟨u,le_trans v w⟩
  have b := h y ⟨le_trans u v,w⟩
  have := k.diff x y u v w
  unfold pair at e b
  grind

theorem Strong.reg (p : Strong c b d e U) (hc : CompleteUnit R) :
    RegTree c b d e U := by
  constructor <;> apply byClosure <;> intro ε a <;> obtain ⟨V,H,J,z,i⟩ := p ε a
  · exact ⟨_,(z.reg hc).1.trunk,i.size.t⟩
  · exact ⟨_,(z.reg hc).1.bridge,i.size.j⟩
  · exact ⟨_,(z.reg hc).1.back,i.size.k⟩
  · exact ⟨_,(z.reg hc).1.side,i.size.a⟩

theorem regularStep (a : Equation c b d e s W U V H) :
    Strong c b d e V := by
  intro ε g
  exact ⟨V,H,⟨_,_,_,_⟩,⟨⟨a.trunk.position,a.trunk.slope⟩,⟨a.bridge.position,a.bridge.slope⟩,
    ⟨a.back.position,a.back.slope⟩,⟨a.side.position,a.side.slope⟩,a.joined,a.target,a.reflecting⟩,
    identical rfl (le_of_lt g)⟩

noncomputable def Frame.flow (D₀ : Frame c b d e r W) (N : Ultra R) (t:R) (U:Arbor.Tree R) :
    Arbor.Tree R :=
  ⟨fun x => value N (fun h => (D₀.seq U h (tick h t)).trunk x),
   fun x => value N (fun h => (D₀.seq U h (tick h t)).bridge x),
   fun x => value N (fun h => (D₀.seq U h (tick h t)).back x),
   fun x => value N (fun h => (D₀.seq U h (tick h t)).side x)⟩

theorem Frame.flowLim (D₀ : Frame c b d e r W) (N : Ultra R) (t:R)
    (a : RegTree c b d e U) (q : Spot c b d e) :
    Lim N (fun h => q.get (D₀.seq U h (tick h t))) (q.get (D₀.flow N t U)) := by
  obtain ⟨B,l,k⟩ := boundedTree a
  have y : q.get (D₀.flow N t U)=value N (fun h => q.get (D₀.seq U h (tick h t))) := by
    cases q <;> rfl
  rw [y]
  apply toValue D₀.comp N l
  apply D₀.event
  intro h u
  exact ((D₀.walk U a h u).bounded u (le_of_lt l)
    (by rw [D₀.start];exact k) (tick h t)).atSpot q

theorem limitClose {X₁ Y₁ : R → Arbor.Tree R}
    (p : ∀ q : Spot c b d e, Lim N (fun h => q.get (X₁ h)) (q.get U))
    (t : ∀ q : Spot c b d e, Lim N (fun h => q.get (Y₁ h)) (q.get V))
    (w : Lim N f B) (i : N.ev (fun h => Close c b d e (f h) (X₁ h) (Y₁ h))) :
    Close c b d e B U V := by
  intro q
  have v := (p q).sub (t q)
  have a := (Lim.const N 0).sub w
  rw [show 0-B= -B by grind] at a
  exact ⟨a.le v (expand i (fun h u => by have := (u q).1;grind)),
    v.le w (expand i (fun h u => (u q).2))⟩

theorem Frame.contract (D₀ : Frame c b d e r W) (N : Ultra R) (t:R)
    (a : RegTree c b d e U) (v : RegTree c b d e V) (l : 0≤B)
    (k : Close c b d e B U V) :
    Close c b d e B (D₀.flow N t U) (D₀.flow N t V) := by
  apply limitClose (X₁:=fun h => D₀.seq U h (tick h t)) (Y₁:=fun h => D₀.seq V h (tick h t))
    (D₀.flowLim N t a) (D₀.flowLim N t v) (Lim.const N B)
  apply D₀.event
  intro h j
  exact (D₀.walk _ a _ j).contract (D₀.walk _ v _ j) j l
    (by rw [D₀.start,D₀.start];exact k) _

end Stopped
