import StoppedGuard
import StoppedFrame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

variable {N : Ultra R}


def Stride (P : Nat → Arbor.Tree R) (C h : R) :=
  ∀ i j,i≤j → -(C*duration h i j)≤site P j-site P i ∧ site P j-site P i≤C*duration h i j

theorem stride (p : Track c b d e h⁻¹ r W P) (v : Clock d r h) (l : 0≤C)
    (w : Size c b d e (C*h) (mix (-1) (P 1) (P 0))) : Stride P C h := by
  have s (k : Nat) : -(C*h)≤site P (k+1)-site P k ∧ site P (k+1)-site P k≤C*h :=
    p.shift.near p v (mul_nonneg l (le_of_lt v.pos)) w k
  intro i j a
  induction j with
  | zero =>
    rw [show i=0 by omega];unfold duration;grind
  | succ j ih =>
    by_cases t : i=j+1
    · rw [t];unfold duration;grind
    have := ih (by omega)
    have := s j
    unfold duration at *
    rw [Semiring.natCast_succ]
    grind (ematch := 0)

theorem Shape.moves (p : Shape c b d e U V J) (D₀ : Frame c b d e r W) :
    ∃ M,0≤M ∧ ∀ h,Clock d r h → Stride (D₀.seq U h) M h := by
  obtain ⟨i,j⟩:=p.reg D₀.comp
  obtain ⟨B,m,w⟩:=boundedTree i
  obtain ⟨C,l,k⟩:=boundedTree j
  have a:=mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) D₀.charge) (le_of_lt m)
  have u : 0≤C+2*r*B:=by grind
  refine ⟨_,u,?_⟩
  intro h v
  have z:=D₀.walk _ i h v
  obtain ⟨_,q⟩:=z 0
  rw [D₀.start] at q
  apply stride z v u
  rw [D₀.start]
  exact p.bound q v (le_of_lt l) w k (le_of_lt m)
#print axioms Shape.moves

end Stopped
