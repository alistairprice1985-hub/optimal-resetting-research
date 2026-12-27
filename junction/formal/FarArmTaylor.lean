import FarArmEstimate
import FarArmBudget
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
variable {m : Nat→R→R} {v₀ : R → YLow.Jet R}

def gapValue (Y : R→R) (a x : R) := a*(1-Y a)*Y x-Y a*x*(1-Y x)
def loadAt (m : Nat→R→R) (s : R) := s*m 0 s

theorem key (m : Nat→R→R) (a s : R) : gapValue (loadAt m) a s=s*residual m a 0 s := by
  unfold gapValue loadAt residual
  simp only [hit]
  grind

def estimate (Y : R→R) (a δ : R) :=
  ∀ s, δ≤s →
  gapValue Y a s ≤ s*cost δ*(s-a)^3 ∨ gapValue Y a s ≤ s*cost δ*(a-s)^3

theorem expansion (hc : CompleteUnit R) (p : Sums m) (v : Short.Curve v₀)
    (l : 0<δ) (i : δ≤a) (j : a≤384) (w : (v₀ a).d=0) (z : (v₀ a).dd≤0)
    (e : ∀ x,0<x → (v₀ x).v*hit m 0 x=m 0 x) :
    estimate (loadAt m) a δ := by
  have h:=lt_of_lt_of_le l i
  obtain ⟨u₁,u₂,u₃⟩:=contact p.ladder v h e (p.nonnegative 0 a h) w z
  have q:=derivs (residualLadder p.ladder a)
  intro s t
  have m₀:=lt_of_lt_of_le l t
  rw [key]
  rcases (show a≤s ∨ s≤a from le_total) with r|r
  · have v:=q.right (C:=cost δ) hc h r u₁ u₂ u₃ (by
      intro x a' _
      have :=(p.limit h j l (le_trans i (le_of_lt a'))).1
      grind)
    left
    have :=mul_le_mul_of_nonneg_left v (le_of_lt m₀)
    grind
  have v:=q.left (C:=cost δ) hc m₀ r u₁ u₂ u₃ (by
    intro x a' _
    have :=(p.limit h j l (le_trans t (le_of_lt a'))).2
    grind)
  right
  have :=mul_le_mul_of_nonneg_left v (le_of_lt m₀)
  grind
#print axioms expansion

end FarArm

