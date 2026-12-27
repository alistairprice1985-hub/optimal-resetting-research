import CorrectLaunch
import CorrectRange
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
namespace Race
variable (j : Race u) (w : ∀ i, Stripe (u i)) {V F J : R}
variable {a b δ L : R}
theorem prepare (k : Range j V a b δ) (l : 0<L) :
    Late (fun i =>
      V*(u i).e*Raw.coeff j.b j.c j.k (u i).m*L<1-(u i).e^2*b ∧
      1<V*(u i).e*Raw.coeff j.b j.c j.k (u i).m*(L+((u i).K-1)*(L-V*(u i).e))) := by
  obtain ⟨B,q,h⟩ := j.s.scaledLoad j.b j.c j.k
  have e := j.s.el
  have x := ((Lim.const 1).sub (e.sq.mul (Lim.const b))).sub
    ((((Lim.const V).mul e).mul ((e.pow 4).mul q)).mul (Lim.const L))
  have y := ((Lim.const L).sub ((Lim.const V).mul e))
  have t := (((Lim.const V).mul q).mul (((e.pow 8).mul (Lim.const L)).add
    (((Lim.const 1).sub (e.pow 8)).mul y))).sub e.cube
  have p := mul_pos (mul_pos k.vp j.bp) l
  unfold Race.B at p
  apply ((x.low (y:=0) (by grind)).and (t.low (y:=0) (by grind))).imp
  rintro i ⟨m,n⟩
  rw [h]
  refine ⟨by grind,?_⟩
  have c : 0<(u i).e^3 := by
    have z := (u i).ep
    have := mul_pos (mul_pos z z) z;grind
  apply (mul_lt_mul_iff_of_pos_left c).mp
  rw [show (u i).e^3*(V*(u i).e*((u i).e^4*B i)*(L+((u i).K-1)*(L-V*(u i).e)))=
    V*B i*((u i).e^8*L+((u i).K*(u i).e^8-(u i).e^8)*(L-V*(u i).e)) by grind,(u i).ke]
  grind
#print axioms prepare
end Race
end Tip
end Correct
