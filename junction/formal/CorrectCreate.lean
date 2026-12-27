import CorrectTip
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem tipSequence (hc : CompleteUnit R) (P : Tip R → Prop)
    (s : ∀ h : R, 0<h → ∃ f : Tip R, f.e<h ∧ P f) :
    ∃ f : Nat → Tip R, Lim (fun i => (f i).e) 0 ∧ ∀ i, P (f i) := by
  have u (i : Nat) : ∃ f : Tip R, ((i:R)+1)*f.e<1 ∧ P f := by
    have hp : 0<(i:R)+1 := by have := Moments.cast_nn (R:=R) i;grind
    obtain ⟨t,h⟩ := divide hp 1
    have tp : 0<t := (mul_lt_mul_iff_of_pos_left hp).mp (by grind)
    obtain ⟨f,v,q⟩ := s t tp
    exact ⟨f,by have := (mul_lt_mul_iff_of_pos_left hp).mpr v;grind,q⟩
  let f := fun i => Classical.choose (u i)
  have r (i : Nat) : ((i:R)+1)*(f i).e<1 ∧ P (f i) := Classical.choose_spec (u i)
  refine ⟨f,?_,fun i => (r i).2⟩
  intro d hd
  obtain ⟨n,h,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  refine ⟨n,?_⟩
  intro i k
  have l : (n:R)≤(i:R) := by
    induction k with
    | refl => exact le_refl _
    | step k ih => rw [Semiring.natCast_succ];grind
  have y : 0<(i:R)+1 := by have := Moments.cast_nn (R:=R) i;grind
  have := mul_le_mul_of_nonneg_right l (le_of_lt hd)
  have z : (f i).e<d := (mul_lt_mul_iff_of_pos_left y).mp (by have := (r i).1;grind)
  unfold DiskProof.Close
  have := (f i).ep
  grind
#print axioms tipSequence
open Short.RI Tip
namespace Reference
variable {e K H α δ : R}
theorem create (hc : CompleteUnit R) (ep : 0<e) (k : 1≤K) (ke : K*e^8=1)
    (p : 0<α) (hp : 0<H) :
    ∃ t : Tip R, t.e=e ∧ t.K=K ∧ 6*t.x^2=α+H*t.e := by
  have q : 0<α+H*e := by have := mul_pos hp ep;grind
  obtain ⟨u,m⟩ := divide (show (0:R)<6 by grind) (α+H*e)
  obtain ⟨x,xp,o⟩ := DiskProof.positiveRoot hc (show 0<u by grind)
  let a := e^4*x
  have l : 0<a := mul_pos (by have h := mul_pos ep ep;have := mul_pos h h;grind) xp
  have s := layerSegment hc (show 0<4*a by grind) (show a≤4*a by grind) k (le_refl _)
  obtain ⟨y⟩ := solverExists s
  exact ⟨⟨e,K,a,4*a,x,s,y,ep,ke,rfl,rfl⟩,rfl,rfl,by change 6*x^2=α+H*e;rw [o,m]⟩

theorem length (u : Tip R) (h : 12*α=1) (s : 8*H=3*δ) (i : 6*u.x^2=α+H*u.e) :
    9*u.K*u.L^2=2+9*u.e*δ := by
  rw [u.cut,u.ax,show 9*u.K*(4*(u.e^4*u.x))^2=(u.K*u.e^8)*(144*u.x^2) by grind,u.ke]
  have := congrArg (fun v => v*u.e) s
  dsimp only at this
  grind
#print axioms create
end Reference
end Correct
