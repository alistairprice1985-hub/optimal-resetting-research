import CorrectScaled
import CorrectAsymptotics
import CorrectCase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI GreenArm
structure Tip (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  e : R
  K : R
  a : R
  L : R
  x : R
  seg : Segment (layer a L K) L K
  m : Solver seg
  ep : 0<e
  ke : K*e^8=1
  ax : a=e^4*x
  cut : L=4*a

namespace Tip
variable (t : Tip R)
noncomputable def mass := t.e^4*t.m.model.mass
noncomputable def q := t.m.model.energy 0*t.m.model.mass⁻¹
noncomputable def excess (α : R) := t.e⁻¹*(Raw.moment t.m-α)
theorem identity (α : R) : t.e*t.excess α=Raw.moment t.m-α := by
  unfold excess;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have := t.ep;grind),Semiring.one_mul]
theorem xp : 0<t.x := by
  have l := t.seg.len
  have := t.ax
  have := t.cut
  have p := mul_pos t.ep t.ep
  apply (mul_lt_mul_iff_of_pos_left (mul_pos p p)).mp
  grind
theorem data : t.mass=(t.e^8+3)*t.x ∧
    3*(t.e^8+3)*Raw.moment t.m=t.x^2*((t.e^8)^2+9*t.e^8+54) ∧
    15*(t.e^8+3)*t.q=t.x^4*(2*(t.e^8)^3+30*(t.e^8)^2+315*t.e^8+1701) :=
  Cell.scaled t.m t.cut t.ep t.ke t.ax rfl
theorem span : t.m.model.C=4*t.x*t.mass := by
  change t.L*t.seg.mass=_
  rw [mass,t.m.atZero]
  have z : t.L=4*(t.e^4*t.x) := t.cut.trans (congrArg (fun a => 4*a) t.ax)
  have := congrArg (fun v => v*t.seg.mass) z
  dsimp only at this
  grind

structure Run (u : Nat → Tip R) (α H X Q : R) : Prop where
  el : Lim (fun i => (u i).e) 0
  xp : 0<X
  a0 : 6*X^2=α
  size : ∀ i, 6*(u i).x^2=α+H*(u i).e
  eq : 45*(Q-α^2)=(3*X)^4
variable {u : Nat → Tip R} {α H X Q : R}
theorem Run.converges (j : Run u α H X Q) :
    Lim (fun i => (u i).x) X ∧ Lim (fun i => (u i).mass) (3*X) ∧
    Lim (fun i => (u i).excess α) H ∧ Lim (fun i => (u i).q) Q ∧
    Lim (fun i => (u i).m.model.C) (4*X*(3*X)) := by
  obtain ⟨a,b,c,d⟩ := Cell.asymptotics (h:=fun i => (u i).excess α) (q:=fun i => (u i).q)
    j.el (fun i => (u i).xp) j.xp j.a0 j.size
    (fun i => ⟨Cell.slopeDiff (u i).ep (j.size i) (u i).data.2.1 ((u i).identity α),
      (u i).data.2.2⟩) j.eq
  have m : Lim (fun i => (u i).mass) (3*X) := b.congr (fun i => (u i).data.1.symm) rfl
  exact ⟨a,m,c,d,(((Lim.const 4).mul a).mul m).congr (fun i => (u i).span.symm) rfl⟩
#print axioms Run.converges
end Tip
end Correct
