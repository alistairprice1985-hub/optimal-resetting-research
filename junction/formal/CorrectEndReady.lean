import CorrectThinSide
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
def EndReady (V a b δ L : R) (i : Nat) :=
  ∀ w : Stripe (u i), w.L=L → w.v=V → ∀ n, a≤n → n≤b →
    w.cost j.b j.c j.P j.S j.Y j.U 0= -n →
    ∀ r, Inside 384 r → Winner (w.cost j.b j.c j.P j.S j.Y j.U) r →
    EndSide a b ((u i).e*δ) n r
structure EndBad {u : Nat → Tip R} (j : Race u) (V a b δ L : R) (i : Nat) where
  w : Stripe (u i)
  r : R
  n : R
  length : w.L=L
  sv : w.v=V
  lo : a≤n
  hi : n≤b
  height : w.cost j.b j.c j.P j.S j.Y j.U 0= -n
  rate : Inside 384 r
  win : Winner (w.cost j.b j.c j.P j.S j.Y j.U) r
  no : ¬EndSide a b ((u i).e*δ) n r
theorem endReady (k : Range j V a b δ) (L : R) : Late (j.EndReady V a b δ L) := by
  apply Classical.byContradiction
  intro neg
  have pick (n : Nat) : ∃ i, n≤i ∧ Nonempty (EndBad j V a b δ L i) := by
    apply Classical.byContradiction
    intro no
    apply neg
    refine ⟨n,?_⟩
    intro i e w x t u g h l r o v
    apply Classical.byContradiction
    exact fun z => no ⟨i,e,⟨⟨w,r,u,x,t,g,h,l,o,v,z⟩⟩⟩
  let σ := fun i => Classical.choose (pick i)
  have h : Cofinal σ := fun i => (Classical.choose_spec (pick i)).1
  let p : ∀ i, EndBad j V a b δ L (σ i) := fun i => Classical.choice (Classical.choose_spec (pick i)).2
  obtain ⟨N,τ,t,v⟩ := compact (u 0).seg.complete (fun i => (u i).ep) j.s.el
    (fun i => le_trans (le_of_lt k.ap) (p i).lo) (lt_trans k.ap k.ab) (Late.all fun i => (p i).hi)
  have vp := (Lim.const a).le v (Late.all fun i => (p (τ i)).lo)
  have m : Range (j.pick (h.comp t)) V a b δ := ⟨k.vp,k.gap,k.dp,k.ap,k.ab,k.l,k.h,k.safe⟩
  obtain ⟨i,y⟩ := (j.pick (h.comp t)).thinSide (fun i => (p (τ i)).w) (r:=fun i => (p (τ i)).r)
    m (L:=L) ⟨fun i => (p (τ i)).length,fun i => (p (τ i)).sv,fun i => (p (τ i)).height⟩
    v vp (fun i => (p (τ i)).win) (fun i => (p (τ i)).rate.2)
  exact (p (τ i)).no y
#print axioms endReady
end Race
end Tip
end Correct
