import CorrectAdmit
import CorrectCrossing
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol Gate
structure Race (u : Nat → Tip R) where
  b : R
  c : R
  k : R
  P : R → Jet R
  S : R → Jet R
  Y : R → Jet R
  U : R → Jet R
  W : R → Jet R
  A : Nat → R
  H : R
  X : R
  Q : R
  hp : 0<H
  f : Lens b c P S Y U W A k
  s : Run u (A 1) H X Q
namespace Race
variable (j : Race u)
def D := Raw.unit j.b j.c*((j.S 0).d-j.A 1*(j.S 0).v)
def B := Raw.unit j.b j.c*(3*j.X)⁻¹*j.k
def g := j.Q-(j.A 1)^2+j.A 2
noncomputable def cost (w : ∀ i, Stripe (u i)) (i : Nat) := (w i).cost j.b j.c j.P j.S j.Y j.U
theorem bp : 0<j.B := mul_pos (mul_pos (Raw.unitPos j.f.part)
  (inv_pos_iff.mpr (by have := j.s.xp;grind))) j.f.part.kp
theorem gp : 0<j.g := by
  have := j.f.wm
  have r : 0≤(3*j.X)^4 := High.pow_nn (show 0≤3*j.X by have := j.s.xp;grind) 4
  rw [←j.s.eq] at r
  unfold g;grind
theorem dp : 0<j.D := by
  have := j.f.slope
  have := mul_pos (mul_pos j.f.part.bp j.f.part.bp) j.f.part.cp
  exact mul_pos (Raw.unitPos j.f.part) (by grind)

def pick {σ : Nat → Nat} (l : Cofinal σ) : Race (fun i => u (σ i)) :=
  ⟨j.b,j.c,j.k,j.P,j.S,j.Y,j.U,j.W,j.A,j.H,j.X,j.Q,j.hp,j.f,j.s.pick l⟩
variable (w : ∀ i, Stripe (u i)) {V F J : R}
theorem scaling (xp : ∀ i, 0<z i) :
    ∃ x : Nat → R, (∀ i, 0<x i) ∧ ∀ i, (x i)^2*z i=(u i).e := by
  have p (i : Nat) : ∃ a, 0<a ∧ a^2*z i=(u i).e := by
    obtain ⟨y,l⟩ := divide (xp i) (u i).e
    obtain ⟨x,h,k⟩ := DiskProof.positiveRoot (u i).seg.complete
      (show 0<y from (mul_lt_mul_iff_of_pos_left (xp i)).mp (by have := (u i).ep;grind))
    exact ⟨x,h,by rw [k];grind⟩
  exact ⟨fun i => Classical.choose (p i),fun i => (Classical.choose_spec (p i)).1,
    fun i => (Classical.choose_spec (p i)).2⟩

theorem highTest (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) F) (p : 0<Z) :
    Lim (fun i => j.cost w i ((u i).e*Z)) (-peak j.H j.D j.g Z V) := by
  obtain ⟨x,xp,k⟩ := scaling (u:=u) (z:=fun _ => Z) (fun _ => p)
  have y : Lim x 0 := by
    intro a h
    apply (j.s.el.up (mul_pos (mul_pos h h) p)).imp
    intro i m
    have y := xp i
    have b : (x i)^2*Z=(u i).e := k i
    unfold DiskProof.Close
    by_cases e : a≤x i
    · have := mul_le_mul_of_nonneg_right (YLow.product (le_of_lt h) (le_of_lt h) e e) (le_of_lt p)
      grind
    grind
  have l (i : Nat) : (x i)^2*((u i).e*Z)=(u i).e^2 := by
    rw [show (x i)^2*((u i).e*Z)=(u i).e*((x i)^2*Z) by grind,k];grind
  exact (Stripe.profile j.f.part j.s w v vp d xp y (fun i => mul_pos (u i).ep p)
    l (fun _ => rfl) (Lim.const Z) (by grind)).congr (fun _ => rfl) (by unfold peak D g;grind)

theorem lowTest (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) 0) (p : 0<J) :
    ∃ r : Nat → R, (∀ i, 0<r i) ∧ Lim (fun i => j.cost w i (r i)) (low j.B V J) := by
  have jp : 0<J^2 := by have := mul_pos p p;grind
  let z := fun i => (J^2)⁻¹*(u i).e
  have zl : Lim z 0 := ((Lim.const ((J^2)⁻¹)).mul j.s.el).congr (fun _ => rfl) (by grind)
  let r := fun i => (u i).e*z i
  have rp (i : Nat) : 0<r i := mul_pos (u i).ep (mul_pos (inv_pos_iff.mpr jp) (u i).ep)
  have l (i : Nat) : J^2*r i=(u i).e^2 := by
    unfold r z;rw [show J^2*((u i).e*((J^2)⁻¹*(u i).e))=(J^2*(J^2)⁻¹)*(u i).e^2 by grind,
      Field.mul_inv_cancel (by grind)];grind
  exact ⟨r,rp,(Stripe.profile j.f.part j.s w v vp d (fun _ => p) (Lim.const J) rp
    l (fun _ => rfl) zl (by grind)).congr (fun _ => rfl) (by unfold low B;grind)⟩
#print axioms lowTest
#print axioms highTest
end Race
end Tip
end Correct
