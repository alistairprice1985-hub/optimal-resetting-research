import SwitchBMRolle
import SwitchBMKernel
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

variable {xs ys : List R} {vs : List (R → R)}

theorem Good.cat (h : Good ws) (v : Good vs) : Good (ws++vs) := by
  intro u m; rcases List.mem_append.mp m with l|l
  · exact h u l
  exact v u l

theorem Good.single (a : Nice f) (n : ∀ s, 0<s → f s≠0) : Good [f] := by
  intro u m
  have := List.mem_singleton.mp m
  subst u; exact ⟨a,n⟩

theorem runCat (ws vs : List (R → R)) (u : R → R) :
    run (ws++vs) u=run vs (run ws u) := by
  induction ws generalizing u with
  | nil => rfl
  | cons i ws ih => exact ih (wr i u)

theorem kills (ws : List (R → R)) (f : R → R) :
    run (ws++[run ws f]) f=(fun _ => 0) := by
  rw [runCat,run,run]
  funext; unfold wr; grind

structure Hit (f : R → R) (xs : List R) : Prop where
  ord : xs.Pairwise (· < ·)
  pos : ∀ x∈xs, 0<x
  zero : ∀ x∈xs, f x=0

theorem Hit.rest (d : Hit f (x::xs)) : Hit f xs :=
  ⟨(List.pairwise_cons.mp d.ord).2,fun _ m => d.pos _ (by simp [m]),
    fun _ m => d.zero _ (by simp [m])⟩

theorem Hit.shift (d : Hit f xs) (l : ∀ x, 0<x → f x=0 → g x=0) : Hit g xs :=
  ⟨d.ord,d.pos,fun _ m => l _ (d.pos _ m) (d.zero _ m)⟩

theorem Hit.empty (f : R → R) : Hit f [] := ⟨by simp,by simp,by simp⟩

theorem Hit.under (d : Hit f xs) (h : ∀ x, 0<x → f x≠0) : xs.length=0 := by
  cases xs with
  | nil => rfl
  | cons a xs => exact False.elim (h a (d.pos _ (by simp)) (d.zero _ (by simp)))

theorem betweenRoots (hc : CompleteUnit R) (nf : Nice f) (nu : Nice u)
    (nz : ∀ x, 0<x → u x≠0) (d : Hit f (a::xs)) :
    ∃ ys, Hit (wr u f) ys ∧ ys.length=xs.length ∧ ∀ x∈ys, a<x := by
  induction xs generalizing a with
  | nil => exact ⟨[],.empty _,rfl,by simp⟩
  | cons b xs ih =>
    obtain ⟨ys,h,l,p⟩ := ih d.rest
    have ab := (List.pairwise_cons.mp d.ord).1 b (by simp)
    have ap := d.pos a (by simp)
    obtain ⟨z,u0,u1,q⟩ := cross hc ab nf nu (fun _ h _ => nz _ (lt_of_lt_of_le ap h))
      (d.zero a (by simp)) (d.zero b (by simp))
    have v : ∀ y∈ys, z<y := fun y m => lt_trans u1 (p y m)
    refine ⟨z::ys,⟨List.pairwise_cons.mpr ⟨v,h.ord⟩,?_,?_⟩,by simp [l],?_⟩
    · intro x m; rcases List.mem_cons.mp m with rfl|m
      · exact lt_trans ap u0
      exact h.pos _ m
    · intro x m; rcases List.mem_cons.mp m with rfl|m
      · exact q
      exact h.zero _ m
    intro x m; rcases List.mem_cons.mp m with rfl|m
    · exact u0
    exact lt_trans ab (p _ m)

theorem reduce (hc : CompleteUnit R) (h : Good ws) (z : Nice f)
    (d : Hit (run ws f) xs) (nv : Nice v)
    (nz : ∀ s, 0<s → run ws v s≠0) :
    ∃ ys, Hit (run (ws++[run ws v]) f) ys ∧ xs.length ≤ ys.length+1 := by
  rw [runCat,run,run]
  cases xs with
  | nil => exact ⟨[],.empty _,by simp⟩
  | cons x xs =>
    obtain ⟨ys,a,e,_⟩ := betweenRoots hc (h.preserves z) (h.preserves nv) nz d
    exact ⟨ys,a,by simp [e]⟩

#print axioms reduce
end Switch.BM
