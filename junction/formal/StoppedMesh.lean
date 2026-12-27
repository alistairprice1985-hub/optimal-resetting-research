import StoppedChoice
import VolDarboux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open DiskProof
variable {U : Ultra R} {P Q : R → Prop}

open Moments

theorem equalStep (hc : CompleteUnit R) (p : 0<e) (u : 0≤B) (q : 0≤C)
    (i : 0≤x) : ∃ n : Nat, ∃ h : R, 0≤h ∧ (n:R)*h=x ∧ B*h≤e ∧ C*h≤e := by
  have a:=mul_nonneg u i
  have b:=mul_nonneg q i
  obtain ⟨n,w,_⟩:=stepCount hc p (show 0<1+(B+C)*x by grind)
  have k : 0<(n:R) := by
    by_cases d : (n:R)≤0
    · have :=mul_le_mul_of_nonneg_right d (le_of_lt p);grind
    grind
  have j : (n:R)*(x*(n:R)⁻¹)=x := by
    rw [show (n:R)*(x*(n:R)⁻¹)=x*((n:R)*(n:R)⁻¹) by grind,
      Field.mul_inv_cancel (by grind),Semiring.mul_one]
  refine ⟨n,_,mul_nonneg i (le_of_lt (inv_pos_iff.mpr k)),j,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_left k).mp
    have :=congrArg (fun z => B*z) j
    grind
  apply (mul_le_mul_iff_of_pos_left k).mp
  have :=congrArg (fun z => C*z) j
  grind

def AtStep (h t : R) (n : Nat) := (n:R)*h≤t ∧ t<(n:R)*h+h

theorem indexExists (hc : CompleteUnit R) (p : 0<h) (l : 0≤t) :
    ∃ n, AtStep h t n := by
  by_cases a : t=0
  · exact ⟨0, by unfold AtStep;rw [a,Semiring.natCast_zero];grind⟩
  obtain ⟨n,b,c⟩:=stepCount hc p (show 0<t by grind)
  cases n with
  | zero => rw [Semiring.natCast_zero] at b;grind
  | succ n =>
    rw [Semiring.natCast_succ] at b c
    exact ⟨n,by unfold AtStep;grind⟩

theorem AtStep.mono (a : AtStep h x i) (b : AtStep h y j) (p : 0<h) (l : x≤y) : i≤j := by
  by_cases e : j+1≤i
  · have :=mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le (R:=R) _ _ e) (le_of_lt p)
    rw [Semiring.natCast_succ] at this
    unfold AtStep at a b;grind
  omega

noncomputable def tick (h t : R) : Nat := by
  classical
  exact if a : ∃ n,AtStep h t n then Classical.choose a else 0

theorem tickAt (hc : CompleteUnit R) (p : 0<h) (l : 0≤t) : AtStep h t (tick h t) := by
  have a:=indexExists hc p l
  unfold tick;rw [dif_pos a];exact Classical.choose_spec a

theorem tickLim (hc : CompleteUnit R) (U : Ultra R) (l : 0≤t) :
    Lim U (fun h => (tick h t:R)*h) t := by
  intro d p
  apply U.small
  refine ⟨d,p,?_⟩
  intro h i u
  have a:=tickAt hc i l
  unfold AtStep at a
  unfold Close;grind
#print axioms tickLim

end Stopped
