import PrismFrame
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

theorem pointMatrix {m : Matrix R} (p : Basis 0 s ρ m) :
    m.C=1 ∧ m.S=0 ∧ m.E=0 ∧ m.D=1 := by
  obtain ⟨_,_,_,h,i,j,k⟩ := p.first
  obtain ⟨_,_,_,l,o,f,g⟩ := p.second
  grind

theorem make (hc : CompleteUnit R) (l : 0≤L) (v : Density L ρ) :
    ∃ T φ, Frame L ρ T φ := by
  obtain ⟨M,p⟩ := chooseBasis hc l v
  obtain ⟨U,V,h,j,w⟩ := matrices hc l v p
  obtain ⟨P,k,y⟩ := reverseCurve hc l v p
  let T (H : R → R) : R → High.Block R := fun t => ⟨U t,V t,⟨(M t).E,H t,0⟩,P t⟩
  have basis : ∀ H t,0<t → Basis L t ρ (values (T H t)) := by
    intro H t ht
    have a := p t ht
    unfold values T
    dsimp only
    rw [(w t ht).1,(w t ht).2,y t ht]
    exact a
  by_cases e : L=0
  · subst L
    have const : ∀ t,0<t → T (fun _ => 0) t=High.empty R := by
      intro t ht
      have d : U t=High.oneJ R := (curve h.curve).agree (constantCurve 1)
        (fun x a => (w x a).1.trans (pointMatrix (p x a)).1) ht
      have f : V t=High.zeroJ R := (curve j.curve).agree (constantCurve 0)
        (fun x a => (w x a).2.trans (pointMatrix (p x a)).2.1) ht
      have g : P t=High.oneJ R := k.agree (constantCurve 1)
        (fun x a => (y x a).trans (pointMatrix (p x a)).2.2.2) ht
      simp only [T,d,f,g,(pointMatrix (p t ht)).2.2.1]
      rfl
    refine ⟨T (fun _ => 0),fun _ => 0,l,v,basis _,fun _ _ => h,fun _ _ => j,k,
      derOf (Moments.Der.const 0) (fun x a => (pointMatrix (p x a)).2.2.1)
        (fun _ _ => rfl),?_,fun _ t ht => ⟨rfl,const t ht⟩,_,Moments.Der.const 0⟩
    intro t ht
    rw [const t ht]
    simp only [High.empty,High.zeroJ]; grind
  obtain ⟨H,φ,f,i,d,u⟩ := fluxDer hc (show 0<L by grind) v p (curve h.curve) (curve j.curve) k w y
  exact ⟨T H,φ,l,v,basis _,fun _ _ => h,fun _ _ => j,k,i,u,fun a => False.elim (e a),_,d⟩

#print axioms make

end Prism
