import SwitchHub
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

theorem indicator (i k : Nat) : 0≤unit R k i := by unfold unit; split <;> grind

namespace Safe
variable (g : Safe z xs u τ H X)
include g

theorem off (hi : i∈states z xs) (ne : i≠k) :
    (model z xs u τ H X).matrix i k≤0 := by
  unfold Rows.matrix
  have up := g.up; have tau := g.eq
  have zero : unit R k i=0 := if_neg ne
  rcases stateMem.mp hi with rfl|⟨_,rfl⟩|⟨j,hj,rfl|rfl⟩
  · rw [Rows.central]
    dsimp only [model]
    have base := mul_nonneg (mul_nonneg g.hn (le_of_lt g.tp)) (indicator (R:=R) 1 k)
    have sum : total xs (fun j => out j*(unit R k 0-unit R k (left j)))≤0 := by
      apply nonpositive
      intro j l
      have v := g.v j l
      have := mul_nonneg (le_of_lt (mul_pos v.mp v.ap)) (indicator (R:=R) (left j) k)
      unfold out; rw [zero]; grind
    simp only [zero] at sum ⊢; grind
  · rw [Rows.base]
    dsimp only [model]
    have := mul_nonneg (show 0≤τ-4*u by grind) (indicator (R:=R) 0 k)
    rw [zero]; grind
  · rw [((model z xs u τ H X).pair g.nd hj).1]
    dsimp only [model]
    have h := g.live hj
    have := mul_nonneg (show 0≤half j.a-(8-θ X j)*u by grind) (indicator (R:=R) 0 k)
    have := mul_nonneg (show 0≤half j.a by grind) (indicator (R:=R) (right j) k)
    rw [zero]; grind
  · rw [((model z xs u τ H X).pair g.nd hj).2]
    dsimp only [model]
    have h := g.live hj
    have := mul_nonneg (show 0≤j.a-(8+θ X j)*u by grind) (indicator (R:=R) 0 k)
    rw [zero]; grind

theorem kill (hi : i∈states z xs) :
    0<act (states z xs) (model z xs u τ H X).matrix (fun _ => 1) i := by
  rw [Rows.actEq _ (g.lin hi)]
  rcases stateMem.mp hi with rfl|⟨_,rfl⟩|⟨j,hj,rfl|rfl⟩
  · rw [Rows.central]
    dsimp only [model]
    have v : 0≤massX xs X := by
      apply nonnegative
      intro j l; have := g.p.amp j
      exact mul_nonneg (by grind) (le_of_lt (g.v j l).mp)
    rw [vanish _ _ (by intros; grind)]
    have := g.hn
    have := mul_pos g.up (show 0<1+H+massX xs X by grind); grind
  · rw [Rows.base]
    dsimp only [model]; have := g.up; grind
  · rw [((model z xs u τ H X).pair g.nd hj).1]
    dsimp only [model]; have := g.live hj; have := halfEq j.a; grind
  · rw [((model z xs u τ H X).pair g.nd hj).2]
    dsimp only [model]; have := g.live hj; grind

theorem physical : FiniteChain.Physical (graph z xs u τ H X) (states z xs) (point R) 0 :=
  ⟨⟨fun _ hi _ _ ne => g.off hi ne,fun _ => 1,fun _ hi => ⟨by grind,g.kill hi⟩⟩,
    fun _ hi => le_of_lt (g.kill hi),fun i _ => by unfold point; split <;> grind⟩

noncomputable def active (z : Bool) (xs : List (Site R)) (u τ H : R) (X : Nat → R) :=
  FiniteChain.mean (graph z xs u τ H X) (states z xs) (point R) 0

theorem activePos (l : 0≤r) : 0<active z xs u τ H X r :=
  (g.physical.uniqueMean (stateND z g.nd) (normal z g.nd) l).1

theorem system (l : 0≤r) :
    ∃ x : Nat → R, x 0 = active z xs u τ H X r ∧
      ∀ i∈states z xs, (model z xs u τ H X).pick i x + r*x i=1+r*x 0 := by
  obtain ⟨x,a,b⟩ := g.physical.sol (stateND z g.nd) (normal z g.nd) l
  rw [ndLaunch] at a
  · refine ⟨x,a,?_⟩
    intro i hi
    rw [←Rows.actEq _ (g.lin hi),←actShift (stateND z g.nd) _ _ _ _ hi,a]
    exact b _ hi
  exact g.nd

end Safe
#print axioms Safe.system
end Switch.Design
