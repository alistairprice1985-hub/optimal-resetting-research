import ArborCut
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

theorem agreePr (p : Pr L F f) (hl : 0≤L) (h : ∀ x, Inside L x → G x=F x) :
    Pr L G f := by
  refine ⟨p.ok,?_⟩
  intro x i
  rw [h _ i,h _ ⟨le_refl _,hl⟩,p.eqn _ i]

theorem homogeneous (hc : CompleteUnit R) (l : 0≤L) (p : Density L ρ)
    (hs : 0≤s) (ha : 0≤a) (hb : 0≤b) :
    ∃ F f, Poisson L s ρ (fun _ => 0) F f ∧ F 0=a ∧ f 0=b ∧ 0≤F L ∧ b≤f L := by
  obtain ⟨K,k⟩ := p.box
  have i : Inside L 0 := ⟨le_refl _,l⟩
  have j : Inside L L := ⟨l,le_refl _⟩
  obtain ⟨U,M,e,t,r⟩ := boundedSolve hc l k (le_trans (p.floor _ i) (k _ i).2) ha hb hs
  have u := p.variation.mul (ofBV t)
  have q := Pr.primitive u hc
  let f := fun x => b+s*I (wt ρ U) x
  have d := (Pr.const hc b).plus (q.scale hc s) hc
  have v := ((Pr.const hc a).plus ((Pr.ident hc).scale hc b) hc).plus
    ((Pr.primitive (q.reg hc) hc).scale hc s) hc
  have m : Pr L U f := by
    have g := agreePr v l (G:=U) r
    rw [show (fun x => 0+b*1+s*I (wt ρ U) x)=f by funext x; unfold f; grind] at g
    exact g
  have y : Pr L f (fun x => ρ x*(s*U x-0)) := by
    rw [show (fun x => 0+s*wt ρ U x)=(fun x => ρ x*(s*U x-0)) by
      funext x; unfold wt; grind] at d
    exact d
  have x := r 0 i
  unfold phi at x
  rw [(q.reg hc).zero hc l] at x
  refine ⟨U,f,⟨l,p.floor,m,y⟩,by grind,?_,(e _ j).1,?_⟩
  · unfold f
    rw [u.zero hc l]
    grind
  have := mul_nonneg hs (((k.mul e).map hc) _ j).1
  unfold f
  grind

theorem particular (hc : CompleteUnit R) (l : 0≤L) (p : Density L ρ)
    (hs : 0≤s) (v : Reg L u) : ∃ F f, Poisson L s ρ u F f ∧ F 0=0 ∧ f 0=0 := by
  have a := Pr.primitive (p.variation.mul v) hc
  have b := Pr.primitive (a.reg hc) hc
  obtain ⟨U,t,r⟩ := signed hc l p hs ((b.reg hc).scale (-1))
  have q := Pr.primitive (p.variation.mul t) hc
  have g := (b.scale hc (-1)).plus ((Pr.primitive (q.reg hc) hc).scale hc s) hc
  have y := agreePr g l (G:=U) r
  have m := (a.scale hc (-1)).plus (q.scale hc s) hc
  rw [show (fun x => -1*wt ρ u x+s*wt ρ U x)=(fun x => ρ x*(s*U x-u x)) by
    funext x; unfold wt; grind] at m
  refine ⟨U,_,⟨l,p.floor,y,m⟩,?_,?_⟩
  · rw [r _ ⟨le_refl _,l⟩]
    unfold drive
    dsimp only
    rw [(a.reg hc).zero hc l,(q.reg hc).zero hc l]
    grind
  rw [(p.variation.mul v).zero hc l,(p.variation.mul t).zero hc l]
  grind

#print axioms particular

end Arbor
