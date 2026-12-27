import SwitchRows
import SwitchCapacity
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

def point (R : Type) [Field R] (i : Nat) (_ : R) : R := if i=0 then 1 else 0
def massX (xs : List (Site R)) (X : Nat → R) :=
  total xs (fun j => θ X j*j.mass)
def half (a : R) := a/2
def out (j : Site R) := 16*j.mass*j.a

def model (z : Bool) (xs : List (Site R)) (u τ H : R) (X : Nat → R) : Rows z xs where
  hub x := (8*u*(1+H+massX xs X))*x 0+(2*H*τ)*(x 0-x 1)+
    total xs (fun j => out j*(x 0-x (left j)))
  one x := τ*x 1-(τ-4*u)*x 0
  first j x := j.a*x (left j)-half j.a*x (right j)-
    (half j.a-(8-θ X j)*u)*x 0
  second j x := j.a*x (right j)-(j.a-(8+θ X j)*u)*x 0

noncomputable def graph (z : Bool) (xs : List (Site R)) (u τ H : R) (X : Nat → R) :=
  Transient.fixed (model z xs u τ H X).matrix

structure Safe (z : Bool) (xs : List (Site R)) (u τ H : R) (X : Nat → R) : Prop where
  v : ValidList xs
  small : ∀ j∈xs, τ<j.a
  nd : (ids xs).Nodup
  up : 0<u
  eq : τ=32*u
  hn : 0≤H
  absent : z=false → H=0
  p : Cube X

theorem halfEq (a : R) : 2*half a=a := by
  have e : half a * 2=a := denom (by grind)
  grind

theorem ndLaunch (z : Bool) (d : (ids xs).Nodup) (t : R) (x : Nat → R) :
    total (states z xs) (fun i => point R i t*x i)=x 0 := by
  rw [single _ (stateND z d) 0 (by simp [states]) _ (by
    intro i _ n; unfold point; rw [if_neg n]; grind)]
  simp [point]; grind

theorem normal (z : Bool) (d : (ids xs).Nodup) :
    normalized (point R) (states z xs) := by
  intro t; rw [blendTotal]; exact ndLaunch z d t (fun _ => 1)

theorem nonnegative {f : Site R → R} (xs : List (Site R)) (h : ∀ j∈xs, 0≤f j) :
    0≤total xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun _ m => h _ (by simp [m]))
    rw [total]; grind

theorem nonpositive {f : Site R → R} (xs : List (Site R)) (h : ∀ j∈xs, f j≤0) :
    total xs f≤0 := by
  induction xs with
  | nil => exact le_refl 0
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun _ m => h _ (by simp [m]))
    rw [total]; grind

namespace Safe
variable (g : Safe z xs u τ H X)
include g

theorem tp : 0<τ := by have := g.up; have := g.eq; grind

theorem live (l : j∈xs) : 0<(8-θ X j)*u ∧ (8-θ X j)*u<half j.a ∧
    0<(8+θ X j)*u ∧ (8+θ X j)*u<j.a ∧ 0<half j.a := by
  have := g.up; have := g.eq; have := g.small _ l; have := halfEq j.a
  have := mul_le_mul_of_nonneg_right (g.p.amp j).1 (le_of_lt g.up)
  have := mul_le_mul_of_nonneg_right (g.p.amp j).2 (le_of_lt g.up)
  grind

theorem lin (hi : i∈states z xs) : Lin (states z xs) ((model z xs u τ H X).pick i) := by
  have d := stateND z g.nd
  have a : Lin (R:=R) (states z xs) (fun x => x 0) := Lin.eval d (by simp [states])
  have pair (j : Site R) (l : j∈xs) : Lin (R:=R) (states z xs) (fun x => x (left j)) ∧
      Lin (R:=R) (states z xs) (fun x => x (right j)) :=
    ⟨Lin.eval d (stateMem.mpr (.inr (.inr ⟨j,l,.inl rfl⟩))),
     Lin.eval d (stateMem.mpr (.inr (.inr ⟨j,l,.inr rfl⟩)))⟩
  rcases stateMem.mp hi with rfl|⟨hz,rfl⟩|⟨j,hj,rfl|rfl⟩
  · rw [Rows.central]
    have t : Lin (states z xs) (fun x => 2*H*τ*(x 0-x 1)) := by
      cases hz : z with
      | false =>
        rw [g.absent hz]; intro x; rw [vanish _ _ (by intros; grind)]; grind
      | true =>
        subst z; exact Lin.scale _ (a.sub (Lin.eval d (by simp [states])))
    exact ((a.scale _).add t).add (Lin.sum xs (fun j x => out j*(x 0-x (left j)))
      (fun j l => Lin.scale _ (a.sub (pair j l).1)))
  · rw [Rows.base]
    exact ((Lin.eval d (i:=1) (by simp [states,hz])).scale τ).sub (a.scale _)
  · rw [((model z xs u τ H X).pair g.nd hj).1]
    exact (((pair j hj).1.scale _).sub ((pair j hj).2.scale _)).sub (a.scale _)
  · rw [((model z xs u τ H X).pair g.nd hj).2]
    exact ((pair j hj).2.scale _).sub (a.scale _)
end Safe
#print axioms Safe.lin
end Switch.Design
