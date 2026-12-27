import FarArmDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

def Test (Z A B : R) (f : R → R) (y : R) :=
  ∃ u v,Short.D f u ∧ Short.D u v ∧
    Z^2*v Z+(A-2)*Z*u Z+(B-A+2)*f Z=y

theorem Test.plus (p : Test Z A B f x) (q : Test Z A B g y) :
    Test Z A B (fun t=>f t+g t) (x+y) := by
  obtain ⟨_,_,a,b,c⟩:=p
  obtain ⟨_,_,d,e,h⟩:=q
  exact ⟨_,_,a.add d,b.add e,by grind⟩
theorem Test.minus (p : Test Z A B f x) (q : Test Z A B g y) :
    Test Z A B (fun t=>f t-g t) (x-y) := by
  obtain ⟨_,_,a,b,c⟩:=p
  obtain ⟨_,_,d,e,h⟩:=q
  exact ⟨_,_,a.sub d,b.sub e,by grind⟩
theorem Test.scale (p : Test Z A B f x) (a : R) :
    Test Z A B (fun t=>a*f t) (a*x) := by
  obtain ⟨_,_,i,j,k⟩:=p
  exact ⟨_,_,FarArm.scale i a,FarArm.scale j a,by rw [←k];grind⟩

theorem term (e₀ : Switch.BM.Exponential E) (Z A B a : R) :
    Test Z A B (fun t=>E (a*t)) (integral E A B (a*Z)) := by
  have r:=expLine e₀ a
  exact ⟨_,_,r,scale r a,by unfold integral Qval;grind⟩

theorem padded (e₀ : Switch.BM.Exponential E) (Z A B a : R) :
    Test Z A B (fun t=>t^2*E (a*t)) (Z^2*diff E A B (a*Z)) := by
  have u:=expLine e₀ a
  have q:=square (Short.D.id (R:=R))
  have r:=(q.mul u).eq (v:=fun t=>2*t*E (a*t)+t^2*(a*E (a*t))) (by intro x _;grind)
  have s:=((scale Short.D.id 2).mul u).add (q.mul (scale u a))
  exact ⟨_,_,r,s,by unfold diff Qval;grind⟩
#print axioms padded

end FarArm

