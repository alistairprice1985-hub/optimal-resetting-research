import ArmAbsData
import ClearSeries
import CorrectProduct

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

theorem convolution (α β : Nat → R) : ArmAbs.conv α β=Correct.con α β := by
  funext n
  induction n generalizing α with
  | zero => unfold ArmAbs.conv; simp only [partialSum,Correct.con];grind
  | succ n ih =>
    rw [Correct.con,←ih]
    unfold ArmAbs.conv
    rw [Count.sum_head]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,shift]

theorem product (hc : CompleteUnit R) (t : Expansion α A) (s : Expansion β B) :
    Expansion (ArmAbs.conv α β) (fun z => A z*B z) := by
  rw [convolution]
  refine ⟨⟨Correct.cn t.entire.nn s.entire.nn,?_⟩,?_⟩
  · intro r hr
    obtain ⟨u,hu⟩ := t.entire.value hc hr
    obtain ⟨v,hv⟩ := s.entire.value hc hr
    rw [Correct.distribute]
    exact ⟨_,(Correct.productInf (t.entire.pos hr) (s.entire.pos hr) hu hv).1⟩
  intro z hz
  rw [Correct.distribute]
  exact Correct.productInf (t.entire.pos sq_nonneg) (s.entire.pos sq_nonneg) (t.sum z hz) (s.sum z hz)

theorem scaled (t : Expansion α A) (l : 0<h) :
    Expansion (fun i => h*α i) (fun z => h*A z) := by
  have eq (r : R) : term (fun i => h*α i) r=fun i => h*term α r i := by
    funext i; unfold term;grind
  refine ⟨⟨fun i => mul_nonneg (le_of_lt l) (t.entire.nn i),?_⟩,?_⟩
  · intro r hr
    obtain ⟨m,H⟩ := t.entire.bound r hr
    refine ⟨h*m,fun n => ?_⟩
    rw [eq,Count.sum_scale]
    exact mul_le_mul_of_nonneg_left (H n) (le_of_lt l)
  intro z hz
  rw [eq]
  exact Correct.scaleInf (t.sum z hz) l

theorem subtract (hc : CompleteUnit R) (t : Expansion α A) (s : Expansion β B)
    (j : ∀ i, β i≤α i) : Expansion (fun i => α i-β i) (fun z => A z-B z) := by
  have u : Entire (fun i => α i-β i) := by
    refine ⟨fun i => by have := j i;grind,?_⟩
    intro r hr
    obtain ⟨m,H⟩ := t.entire.bound r hr
    refine ⟨m,fun n => le_trans ?_ (H n)⟩
    apply Count.sum_mono
    intro i _
    have := s.entire.pos hr i
    unfold term at *
    grind
  refine ⟨u,?_⟩
  intro z hz
  obtain ⟨m,H⟩ := u.value hc (sq_nonneg (a:=z))
  have l := High.transferSum (a:=1) (b:=-1) (c:=-1)
    (t.entire.pos sq_nonneg) (s.entire.pos sq_nonneg) (u.pos sq_nonneg) (t.sum z hz) (s.sum z hz) H
    (by intro i; unfold term; grind)
  have k := High.transferSum (a:=-1) (b:=1) (c:=1)
    (t.entire.pos sq_nonneg) (s.entire.pos sq_nonneg) (u.pos sq_nonneg) (t.sum z hz) (s.sum z hz) H
    (by intro i; unfold term; grind)
  rw [show A z-B z=m by grind]
  exact H

end Radiant

