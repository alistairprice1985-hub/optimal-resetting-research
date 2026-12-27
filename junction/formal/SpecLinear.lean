import RegModel
import DiskPartition
import HighScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Spec
variable {X Y Z : Test L}
def add (X : Test L) (c : R) (Y : Test L) : Test L :=
  ⟨_,X.property.add (Y.property.scale c)⟩
def mul (a : R) (X : Test L) : Test L := ⟨_,X.property.scale a⟩

theorem linJ (hc : CompleteUnit R) (v : Reg L w) (X Y Z : Test L)
    (a : R) (p : Inside L x) :
    J w (add X a Y) Z x=J w X Z x+a*J w Y Z x :=
  (regOp hc L).linear (f:=mult w (add X a Y) Z) (g:=mult w X Z) (h:=mult w Y Z)
    (t:=a) (jm v _ _) (jm v _ _) (jm v _ _) (by
      intro t _
      unfold mult add
      grind) x p

theorem sJ (hc : CompleteUnit R) (v : Reg L w) (X Y Z : Test L)
    (a : R) (p : Inside L x) (e : ∀ t, Inside L t → X.val t=a*Y.val t) :
    J w X Z x=a*J w Y Z x := by
  have u := (regOp hc L).linear (f:=mult w X Z) (g:=fun _ => 0) (h:=mult w Y Z)
    (t:=a) (jm v _ _) (regularC _) (jm v _ _) (by
      intro t ht
      unfold mult
      rw [e _ ht]
      grind) x p
  change J w X Z x=I (fun _ => 0) x+a*J w Y Z x at u
  rw [zeroPrim hc p] at u
  grind

end Spec
namespace Segment
variable (p : Segment w L K) (X Y Z : Test L)
theorem addA (a : R) : p.A (Spec.add X a Y) Z=p.A X Z+a*p.A Y Z :=
  Spec.linJ p.complete p.speed.variation X Y Z a (endpoint (le_of_lt p.len))
theorem aAdd (a : R) : p.A Z (Spec.add X a Y)=p.A Z X+a*p.A Z Y := by
  rw [p.formA.sym,p.addA,p.formA.sym X,p.formA.sym Y]
theorem mulA (a : R) : p.A (Spec.mul a X) Z=a*p.A X Z :=
  Spec.sJ p.complete p.speed.variation _ X Z a (endpoint (le_of_lt p.len)) (fun _ _ => rfl)
theorem aMul (a : R) : p.A Z (Spec.mul a X)=a*p.A Z X := by
  rw [p.formA.sym,p.mulA,p.formA.sym X]
theorem addTail (a : R) (i : Inside L x) :
    (p.tail (Spec.add X a Y)).val x=(p.tail X).val x+a*(p.tail Y).val x := by
  unfold tail
  dsimp only
  rw [Spec.linJ p.complete p.speed.variation _ _ _ _ (endpoint (le_of_lt p.len)),
      Spec.linJ p.complete p.speed.variation _ _ _ _ i]
  grind
theorem mulTail (a : R) (i : Inside L x) :
    (p.tail (Spec.mul a X)).val x=a*(p.tail X).val x := by
  have e : ∀ t, Inside L t → (Spec.mul a X).val t=a*X.val t := fun _ _ => rfl
  unfold tail
  dsimp only
  rw [Spec.sJ p.complete p.speed.variation _ _ _ _ (endpoint (le_of_lt p.len)) e,
      Spec.sJ p.complete p.speed.variation _ _ _ _ i e]
  grind
theorem mulGreen (a : R) (i : Inside L x) :
    (p.green (Spec.mul a X)).val x=a*(p.green X).val x := by
  unfold green
  dsimp only
  rw [←(p.tail X).property.scaleI p.complete a i]
  exact (p.tail _).property.equalI ((p.tail X).property.scale a) p.complete i
    (fun _ q => p.mulTail X _ q)
theorem mulB (a : R) : p.B (Spec.mul a X) Z=a*p.B X Z :=
  Spec.sJ p.complete (regularC 1) _ (p.tail X) (p.tail Z) a
    (endpoint (le_of_lt p.len)) (fun _ q => p.mulTail X _ q)
theorem bMul (a : R) : p.B Z (Spec.mul a X)=a*p.B Z X := by
  rw [p.formB.sym,p.mulB,p.formB.sym X]

def Eigen (s : R) (X : Test L) : Prop :=
  ∀ t, Inside L t → (p.green X).val t=s*X.val t
def Perp (V : Test L → Prop) (X : Test L) : Prop :=
  ∀ Y, V Y → p.A X Y=0
def EigenSpace (V : Test L → Prop) : Prop :=
  ∀ Y, V Y → ∃ s, p.Eigen s Y

variable {p X Y Z} {V : Test L → Prop}
theorem Eigen.mul (e : p.Eigen s X) (a : R) : p.Eigen s (Spec.mul a X) := by
  intro t i
  rw [p.mulGreen _ _ i,e _ i]
  unfold Spec.mul
  grind
theorem Eigen.test (e : p.Eigen s X) (Y : Test L) :
    p.B X Y=s*p.A X Y := by
  rw [←p.greenA]
  exact Spec.sJ p.complete p.speed.variation _ X Y s (endpoint (le_of_lt p.len)) e
theorem Perp.mul (e : p.Perp V X) (a : R) : p.Perp V (Spec.mul a X) := by
  intro Y h
  rw [p.mulA,e _ h]; grind
theorem Perp.green (e : p.Perp V X) (u : p.EigenSpace V) : p.Perp V (p.green X) := by
  intro Y h
  obtain ⟨s,l⟩ := u Y h
  rw [p.greenA,p.formB.sym,l.test,p.formA.sym,e _ h]
  grind
theorem normal (p : Segment w L K) (h : 0<p.A X X) :
    ∃ t, 0<t ∧ p.A (Spec.mul t X) (Spec.mul t X)=1 := by
  obtain ⟨t,ht,k⟩ := DiskProof.positiveRoot p.complete h
  refine ⟨t⁻¹,inv_pos_iff.mpr ht,?_⟩
  rw [p.mulA,p.aMul,←k]
  have z := Field.inv_mul_cancel (a:=t) (by grind)
  grind

#print axioms normal
end Segment

end Short.RI
