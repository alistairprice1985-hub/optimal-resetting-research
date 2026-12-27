import CorrectSides
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol Gate
namespace Race
variable (j : Race u) (w : ∀ i, Stripe (u i)) {V F J : R}
variable {a b δ L : R}
def Ready (a b δ L : R) (i : Nat) :=
  ∀ w : Stripe (u i), w.L=L → w.v*(u i).e+w.t=L → a≤w.v → w.v≤b →
    ∀ r, Inside 384 r → Winner (w.cost j.b j.c j.P j.S j.Y j.U) r →
    CorrectSide a b δ (u i).e w.v r
structure Bad {u : Nat → Tip R} (j : Race u) (a b δ L : R) (i : Nat) where
  w : Stripe (u i)
  r : R
  length : w.L=L
  ends : w.v*(u i).e+w.t=L
  lo : a≤w.v
  hi : w.v≤b
  rate : Inside 384 r
  win : Winner (w.cost j.b j.c j.P j.S j.Y j.U) r
  no : ¬CorrectSide a b δ (u i).e w.v r
theorem ready (k : Bracket j a b δ) (l : 0<L) : Late (j.Ready a b δ L) := by
  apply Classical.byContradiction
  intro neg
  have pick (n : Nat) : ∃ i, n≤i ∧ Nonempty (Bad j a b δ L i) := by
    apply Classical.byContradiction
    intro no
    apply neg
    refine ⟨n,?_⟩
    intro i e w x t g h r o v
    apply Classical.byContradiction
    exact fun z => no ⟨i,e,⟨⟨w,r,x,t,g,h,o,v,z⟩⟩⟩
  let σ := fun i => Classical.choose (pick i)
  have h : Cofinal σ := fun i => (Classical.choose_spec (pick i)).1
  let p : ∀ i, Bad j a b δ L (σ i) := fun i => Classical.choice (Classical.choose_spec (pick i)).2
  obtain ⟨V,τ,t,v⟩ := compact (u 0).seg.complete (fun i => (u i).ep) j.s.el
    (fun i => le_of_lt (p i).w.vp) (lt_trans k.ap k.ab) (Late.all fun i => (p i).hi)
  have vp := (Lim.const a).le v (Late.all fun i => (p (τ i)).lo)
  have vb := v.le (Lim.const b) (Late.all fun i => (p (τ i)).hi)
  have m : Bracket (j.pick (h.comp t)) a b δ := ⟨k.ap,k.ab,k.dp,k.gap,k.l,k.h⟩
  obtain ⟨i,y⟩ := (j.pick (h.comp t)).side (fun i => (p (τ i)).w) (r:=fun i => (p (τ i)).r)
    m l (fun i => ⟨(p (τ i)).length,(p (τ i)).ends⟩) v vp vb (fun i => (p (τ i)).win)
    (fun i => (p (τ i)).rate.2)
  exact (p (τ i)).no y
#print axioms ready
end Race
end Tip
end Correct
