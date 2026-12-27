import PrismBatch
import PrismCalm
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

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

def quietPart (β : R) (S₀ M₀ D₀ : Table R) :=
  Witness.mult β (op S₀ (clean S₀ M₀ D₀))

theorem innerLadder (v : ∀ n,Moments.Ladder S₀ n) (j : ∀ n,Moments.Ladder M₀ n)
    (q : ∀ n,Moments.Ladder D₀ n) (β : R) (n : Nat) :
    Moments.Ladder (quietPart β S₀ M₀ D₀) n := multLadder _ (opLadder (v _)
      (diffLadder (j _) (multiply (v _) (q _))))

theorem Split.wide (hc : CompleteUnit R) (p : 0<a^2)
    (h : Split K a Z B U S₀ M₀ D₀) (y : 0<β)
    (q : β*operator S₀ M₀ (a^2)≤1) (b₀ : 0≤B)
    (v : ∀ n,Moments.Ladder S₀ n) (j : ∀ n,Moments.Ladder M₀ n) (n : Nat) :
    Small (scaled (a^2) 1 (quietPart β S₀ M₀ D₀)) n B := by
  obtain ⟨f,u,g⟩ := h.inner
  have t : WideBound (quietPart β S₀ M₀ D₀) (a^2) B n := by
    refine ⟨fun z => real β*f z,⟨fun z hz => (Germ.const _).mul ((g z hz).1 _)⟩,?_,?_⟩
    · intro x hx
      dsimp only
      rw [quietPart,Witness.mult,opValue,u x hx]
      simp <;> grind
    intro z hz
    exact scaledMag (g z hz).2 y q b₀
  exact (t.wide hc p (innerLadder v j h.ladder β _)).small hc p

theorem innerLaw (j : rest K (β*c) β S₀ m U₀ Y₀ 0 s=β*operator (Witness.segment K S₀) M₀ s)
    (D₀ : Table R) :
    Witness.signal K β S₀ m 0 s-quietPart β (Witness.segment K S₀) M₀ D₀ 0 s=
      operator (Witness.segment K S₀) (twin (β*c) β (Witness.segment K S₀) U₀ D₀ Y₀) s := by
  have y := restLaw K (β*c) β S₀ m U₀ Y₀ s
  rw [j] at y
  rw [quietPart,Witness.mult,opValue]
  simp only [operator,twin,side,Witness.mult,clean] at y ⊢
  grind

#print axioms innerLaw

end Prism
