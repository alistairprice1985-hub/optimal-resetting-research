import MomentsRenewal
import ShortSlope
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

theorem restrictD (p : Short.D f g) : Der f g:=by
  intro x i
  obtain ⟨d,l,u,v,t⟩:=p.jet x (le_of_lt i)
  obtain ⟨s,y,w,z⟩:=smaller l i
  exact ⟨s,y,u,v,fun h a b=>t _ (by grind) (by grind) (by grind)⟩

theorem dScale (p : Der f g) (a : R) : Der (fun x=>a*f x) (fun x=>a*g x) :=
  ((Der.const _).mul p).eq (by intro x;grind)

def residual (m : Nat→R→R) (a : R) (i : Nat) (x : R) :=
  a*hit m 0 a*m i x - a*m 0 a*hit m i x

theorem residualLadder (p : Ladder m 3) (a : R) : Ladder (residual m a) 3 := by
  intro i l
  exact ((dScale (p i l) _).sub (dScale (ladderHit p i l) _)).eq
    (by intro x;unfold residual;grind)

structure Chain (f g F G : R→R) : Prop where
  one : Der f g
  two : Der g F
  three : Der F G

theorem derivs (p : Ladder m 3) :
    Chain (m 0) (fun x=> -m 1 x) (fun x=>2*m 2 x) (fun x=> -6*m 3 x) := by
  have u:=p 0 (by omega)
  have v:=p 1 (by omega)
  have w:=p 2 (by omega)
  refine ⟨u.eq ?_,?_,(dScale w 2).eq ?_⟩
  · intro x;rw [Semiring.natCast_succ,Semiring.natCast_zero];grind
  · have b:=dScale v (-1)
    rw [show (fun x=> -1*m 1 x)=(fun x=> -m 1 x) by funext;grind] at b
    exact b.eq (by intro x;rw [Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero];grind)
  intro x
  rw [Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero]
  grind
#print axioms derivs

end FarArm

