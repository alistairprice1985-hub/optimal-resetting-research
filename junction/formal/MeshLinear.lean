import SpecSequence
import BridgePartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Cells
variable {X : Nat → Test L} {D : Nat → R} (v : Nat → R)
def combination (X : Nat → Test L) (v : Nat → R) : Nat → Test L
  | 0 => ⟨_,regularC 0⟩
  | n+1 => Spec.add (combination X v n) (v n) (X n)

theorem linear (X : Nat → Test L) (n : Nat) (a t : R) :
    Count.Linear (fun v => a*(combination X v n).val t) := by
  intro x y b c
  induction n with
  | zero => simp only [combination]; grind
  | succ n ih =>
    change a*((combination X (fun i => b*x i+c*y i) n).val t+(b*x n+c*y n)*(X n).val t)=
      b*(a*((combination X x n).val t+x n*(X n).val t))+
      c*(a*((combination X y n).val t+y n*(X n).val t))
    grind

theorem zeroJ (hc : CompleteUnit R) (l : 0≤L) (k : Reg L w) (Y : Test L) :
    J w (combination X v 0) Y L=0 := by
  rw [Spec.sJ hc k _ Y Y 0 (endpoint l)
    (by intro t _; change 0=0*Y.val t; grind)]
  grind

structure Diagonal (w : R → R) (X : Nat → Test L) (D : Nat → R) : Prop where
  weight : Reg L w
  orth : ∀ i j, i<j → J w (X j) (X i) L=0
  diagonal : ∀ i, J w (X i) (X i) L=D i

theorem Diagonal.off (h : Diagonal w X D) (hc : CompleteUnit R) (l : 0≤L)
    (i j : Nat) (e : i≤j) : J w (combination X v i) (X j) L=0 := by
  induction i with
  | zero => exact zeroJ v hc l h.weight _
  | succ i ih =>
    rw [combination,Spec.linJ hc h.weight _ _ _ _ (endpoint l),ih (by omega),
      jsym w (X i),h.orth i j e]
    grind

theorem Diagonal.total (h : Diagonal w X D) (hc : CompleteUnit R) (l : 0≤L) (n : Nat) :
    J w (combination X v n) (combination X v n) L=
    partialSum (fun i => D i*(v i)^2) n := by
  induction n with
  | zero => exact zeroJ v hc l h.weight _
  | succ n ih =>
    rw [combination,Spec.linJ hc h.weight _ _ _ _ (endpoint l),jsym w (combination X v n),
      Spec.linJ hc h.weight _ _ _ _ (endpoint l),ih,
      jsym w (X n) (Spec.add _ _ _),Spec.linJ hc h.weight _ _ _ _ (endpoint l),
      jsym w (X n) (combination X v n),h.off v hc l n n (by omega),h.diagonal,partialSum]
    grind

theorem derivative {Y : Nat → Test L} (hc : CompleteUnit R)
    (p : ∀ i, Pr L (X i).val (Y i).val) (n : Nat) :
    Pr L (combination X v n).val (combination Y v n).val := by
  induction n with
  | zero => exact Pr.const hc _
  | succ n ih => exact ih.plus ((p n).scale hc (v n)) hc
#print axioms Diagonal.total
end Cells

end Short.RI
