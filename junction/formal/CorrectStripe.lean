import CorrectCouple
import CorrectAlgebra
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
structure Stripe (u : Tip R) where
  L : R
  v : R
  t : R
  d : R
  vp : 0<v
  tp : 0<t
  fits : v*u.e+t≤L
  dy : d*(v*t)=u.e^3
  seg : Segment (layer (v*u.e) (v*u.e+t) u.K) L u.K
  n : Solver seg

namespace Stripe
variable {t : Tip R} (a : Stripe t)
noncomputable def input (r : R) := (t.e^2)⁻¹*(a.v*t.e*(r*a.n.model.rho r)-1)
theorem value (r : R) : a.v*t.e*(r*a.n.model.rho r)=1+t.e^2*a.input r := by
  unfold input
  rw [←Semiring.mul_assoc (t.e^2) ((t.e^2)⁻¹),Field.mul_inv_cancel (by have := mul_pos t.ep t.ep;grind)]
  grind
theorem dp : 0<a.d := by
  have i := mul_pos (mul_pos t.ep t.ep) t.ep
  apply (mul_lt_mul_iff_of_pos_right (mul_pos a.vp a.tp)).mp
  rw [a.dy];grind

theorem law {x : Nat → R} {V D Y : R} (w : ∀ i, Stripe (u i))
    (ep : Lim (fun i => (u i).e) 0) (v : Lim (fun i => (w i).v) V) (vp : 0<V)
    (d : Lim (fun i => (w i).d) D) (xp : ∀ i, 0<x i) (xl : Lim x Y)
    (rp : ∀ i, 0<r i) (rl : Lim r 0) (eq : ∀ i, (x i)^2*r i=(u i).e^2)
    (vanish : D*Y^2=0) :
    Lim (fun i => (w i).input (r i)) (-(V⁻¹*Y)) := by
  have z := (v.inv vp).mul xl
  refine Barrier.limit (ep.sq.congr (fun _ => rfl) (by grind)) z
    ((d.mul xl.sq).congr (fun _ => rfl) vanish)
    ((v.sq.mul rl).congr (fun _ => rfl) (by grind))
    (fun i => by have := mul_pos (u i).ep (u i).ep;grind)
    (fun i => le_of_lt (mul_pos (inv_pos_iff.mpr (w i).vp) (xp i)))
    (fun i => mul_nonneg (le_of_lt (w i).dp) sq_nonneg) ?_
  exact fun i => Barrier.scaled (w i).n (u i).ep (xp i) (rp i) (eq i) (u i).ke
    (w i).dy (w i).vp (w i).tp (w i).fits _ ((w i).value _)
#print axioms law
end Stripe
end Tip
end Correct
