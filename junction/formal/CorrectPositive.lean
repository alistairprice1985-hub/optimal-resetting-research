import CorrectReady
import CorrectBuild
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
include j
theorem contrast : Late (fun i => 1<(u i).K) := by
  apply ((j.s.el.pow 8).up (show (0:R)^8<1 by grind)).imp
  intro i e
  have k := (u i).seg.bound
  have := (mul_lt_mul_iff_of_pos_left k).mpr e
  rw [(u i).ke] at this
  grind

theorem positiveTie (l : 0<L) (q : 16*j.D^2*j.g<j.B*j.H^4) :
    Late (fun i => ∃ (w : Stripe (u i)) (r s : R), w.L=L ∧ w.v*(u i).e+w.t=L ∧
      0<r ∧ CoMin (raw j.P j.S j.Y j.U (u i).m.model.X w.n.model.X) r s) := by
  obtain ⟨a,b,δ,k⟩ := j.bracket q
  have f := ((Lim.const b).mul j.s.el).up (show b*0<L by grind)
  have z := (j.s.el.mul (Lim.const δ)).up (show 0*δ<384 by grind)
  apply ((j.contrast.and f).and (z.and (j.ready k l))).imp
  rintro i ⟨⟨kp,t⟩,g,h⟩
  obtain ⟨w,D,m,o,p,s⟩ := Stripe.build (u i) kp k.ap k.ab t
  have i0 : Inside 1 (0:R) := ⟨le_refl _,zero_le_one⟩
  have i1 : Inside 1 (1:R) := ⟨zero_le_one,le_refl _⟩
  have ok (y : R) (v : Inside 1 y) := h (w y) (s y v).1 (s y v).2.1
    (s y v).2.2.1 (s y v).2.2.2
  have first (r : R) (e : Inside 384 r)
      (x : Winner ((w 0).cost j.b j.c j.P j.S j.Y j.U) r) : r<(u i).e*δ := by
    have := (ok 0 i0 r e x).2
    grind
  have last (r : R) (e : Inside 384 r)
      (x : Winner ((w 1).cost j.b j.c j.P j.S j.Y j.U) r) : (u i).e*δ<r := by
    have := (ok 1 i1 r e x).2
    grind
  have u0 := mul_pos (u i).ep k.dp
  obtain ⟨y,r,v,jy,rr,_,_,eq,win⟩ := Stripe.crossing m j.f u0 g first last
    (fun y iy c => by have := (ok y iy _ ⟨le_of_lt u0,le_of_lt g⟩ c).2;grind)
  exact ⟨w y,r,v,(s y jy).1,(s y jy).2.1,(ok y jy _ ⟨eq.1,by grind⟩ win).1,eq⟩
#print axioms positiveTie
end Race
end Tip
end Correct
