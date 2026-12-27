import SwitchBMKernel
import SwitchBMSides
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}


open Classical in
noncomputable def trunc (x : R) : R := if x<0 then 0 else x*x
def quad (E : R → R) (a x s : R) :=
  (2+2*((x-a)*s)+((x-a)*s)*((x-a)*s))*heat E x s

open Classical in
noncomputable def cap (E : R → R) (a x : R) :=
  if x<a then (fun s => 2*heat E a s) else quad E a x

theorem quadPair (e : Exponential E) (a : R) : Pair (quad E a) := by
  have d : Pair (fun x s => (x-a)*s) := (Pair.col (Nice.id.sub (.const a))).mul (.row Nice.id)
  have t : Pair (fun _ _ : R => (2:R)) := .row (.const _)
  exact ((t.add (t.mul d)).add (d.mul d)).mul (.heat e)

theorem quadX (e : Exponential E) (a x : R) :
    dx (quad E a) x = (fun s => -((x-a)*(x-a))*atom E x s) := by
  funext s
  have b := ((Nice.id.sub (.const a)).mul (.const s))
  have d : Diff (fun x => (x-a)*s) (fun _ => s) :=
    ((Diff.id.sub (Diff.const a)).mul (Diff.const s)).eq (by intros; grind)
  have k : Diff (fun x => heat E x s) (fun x => -s*heat E x s) := by
    rw [show (fun x => heat E x s)=heat E s by funext; exact mirror _ _ _]
    exact (e.linear (-s)).eq (by intro x; rw [mirror]; rfl)
  have v := ((Diff.const (2:R)).add ((Diff.const 2).mul d)).add (d.mul d)
  have u := congrFun (derEq (v.mul k)) x
  unfold dx quad atom; exact u.trans (by grind)

theorem capNice (e : Exponential E) (a x : R) : Nice (cap E a x) := by
  unfold cap; split
  · exact (Nice.const _).mul ((Pair.heat e).sec _)
  exact (quadPair e a).sec _

theorem capLeft (h : x≤a) : cap E a x=(fun s => 2*heat E a s) := by
  unfold cap; split
  · rfl
  have e : x=a := by grind
  subst x; funext s; unfold quad; grind

theorem capRight (h : a≤x) : cap E a x=quad E a x := by
  unfold cap; rw [if_neg (by grind)]

theorem capSlope (e : Exponential E) (h : Good ws) (a s : R) :
    LocalDer (fun x => run ws (cap E a x) s)
      (fun x => -trunc (x-a)*run ws (atom E x) s) := by
  refine ⟨[a],?_⟩
  intro b c l v
  rcases v a (by simp) with k|k
  · have p := quadPair e a
    refine ⟨_,(p.runPair h).first s,?_,?_⟩
    · intro x m _; dsimp only; rw [capRight (le_trans k m)]; rfl
    intro x m _
    have t := congrFun (derEq (p.runDiff h s)) x
    change _=der (fun y => run ws (quad E a y) s) x
    rw [t,quadX e,h.scale ((atomPair e).sec _)]
    dsimp only; unfold trunc; rw [if_neg (by grind)]
  refine ⟨_,Nice.const (run ws (fun s => 2*heat E a s) s),?_,?_⟩
  · intro x _ m; dsimp only; rw [capLeft (le_trans m k)]
  intro x _ m
  rw [derEq (Diff.const _)]
  dsimp only; unfold trunc; rw [if_pos (by grind)]; grind

#print axioms capSlope
end Switch.BM
