import SemigroupTail
import StoppedMain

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

open Short.RI.Occ Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R}

def Total (S₁:R → Arbor.Tree R → Arbor.Tree R) (x:R) :=
  (∀ t y, Short.Vol.Lower (tail S₁) t y → y≤x) ∧
    ∀ v,(∀ t y, Short.Vol.Lower (tail S₁) t y → y≤v) → x≤v

theorem tailExpected {Q:R → Obs R → R} (w : PositiveLaw w₀ w₁ w₂ b c d e r Q)
    (v : ∀ t,0<t → survival Q t=(S₁ t (unit R)).back 0) :
    ∀ x, Total S₁ x ↔ Expected Q x := by
  have eq : ∀ t,0≤t → tail S₁ t=survival Q t := by
    intro t p
    unfold tail
    split
    next a => exact (v t a).symm
    next a => rw [show t=0 by grind,w.start]
  have g (t y:R) : Short.Vol.Lower (tail S₁) t y ↔ Short.Vol.Lower (survival Q) t y := by
    constructor
    · intro h
      induction h with
      | start => exact .start
      | step j k l ih =>
        apply Short.Vol.Lower.step ih k
        intro x a b₁
        rw [←eq _ (le_trans j.nn a)]
        exact l x a b₁
    intro h
    induction h with
    | start => exact .start
    | step j k l ih =>
      apply Short.Vol.Lower.step ih k
      intro x a b₁
      rw [eq _ (le_trans j.nn a)]
      exact l x a b₁
  intro x
  unfold Total Expected
  simp only [g]

theorem mediumDynamics (hc : CompleteUnit R) (g₀ : Medium w₀ w₁ w₂ b c d e K) (i : 0≤r) :
    ∃ T Q, Killed c b d e r (oriented b c w₀ w₁ w₂) T ∧
      PositiveLaw w₀ w₁ w₂ b c d e r Q ∧
      (∀ t X,admissible b c d e X → Q t X=(T t (readObs b c X)).back 0) ∧
      ∀ S₁, Killed c b d e r (oriented b c w₀ w₁ w₂) S₁ →
        (∀ L, EdgeC L (tail S₁)) ∧ (∀ t,0≤t → tail S₁ t=survival Q t) ∧
        ∀ x,Total S₁ x ↔ x=physicalMean g₀ hc r := by
  obtain ⟨u,v,w⟩ := g₀.floor
  obtain ⟨a,j,k,m,n⟩ := g₀.lengths
  have h := graph u a j k v w m n
  obtain ⟨T,Q,p,q,z⟩ := killed hc h j i
  refine ⟨T,Q,p,q,z,?_⟩
  intro S₁ s
  have w₁' : ∀ t,0<t → survival Q t=(S₁ t (unit R)).back 0 := by
    intro t tp
    have y := z t (constant 1) (unitReg _ _ _ _)
    exact y.trans (p.uniqueMass s hc h i tp (.back 0 ⟨le_refl _,m⟩))
  refine ⟨s.tailContinuous hc h j,?_,?_⟩
  · intro t l
    unfold tail
    split
    next v₁ => exact (w₁' t v₁).symm
    next => rw [show t=0 by grind,q.start]
  intro x
  exact (tailExpected q w₁' x).trans ((canonical hc g₀).occupation _ i _ q.toLaw x)

#print axioms mediumDynamics
end Stopped
