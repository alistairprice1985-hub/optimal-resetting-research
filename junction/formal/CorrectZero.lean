import CorrectFit
import CorrectEndReady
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
variable {L : R}
theorem zeroTie (l : 0<L) (q : 64*j.D^2*j.g<3*j.B*j.H^4) :
    Late (fun i => ∃ (w : Stripe (u i)) (s : R), w.L=L ∧
      CoMin (raw j.P j.S j.Y j.U (u i).m.model.X w.n.model.X) 0 s) := by
  obtain ⟨V,a,b,δ,k⟩ := j.range q
  have z := (j.s.el.mul (Lim.const δ)).up (show 0*δ<384 by grind)
  apply ((j.contrast.and (j.prepare k l)).and (z.and (j.endReady k L))).imp
  rintro i ⟨⟨kp,x,t⟩,g,h⟩
  obtain ⟨w,D,m,s⟩ := Stripe.launch (u i) j.f.part kp k.vp k.ap k.ab x t
  have i0 : Inside 1 (0:R) := ⟨le_refl _,zero_le_one⟩
  have i1 : Inside 1 (1:R) := ⟨zero_le_one,le_refl _⟩
  have ok (y : R) (v : Inside 1 y) := h (w y) (s y v).1 (s y v).2.1 _
    (s y v).2.2.1 (s y v).2.2.2.1 (s y v).2.2.2.2
  have u0 := mul_pos (u i).ep k.dp
  have first (r : R) (e : Inside 384 r)
      (x : Winner ((w 0).cost j.b j.c j.P j.S j.Y j.U) r) : r<(u i).e*δ := by
    have y := ok 0 i0 r e x
    unfold EndSide at y
    grind
  have last (r : R) (e : Inside 384 r)
      (x : Winner ((w 1).cost j.b j.c j.P j.S j.Y j.U) r) : (u i).e*δ<r := by
    have y := ok 1 i1 r e x
    unfold EndSide at y
    grind
  obtain ⟨y,r,v,jy,rr,_,_,eq,win⟩ := Stripe.crossing m j.f u0 g first last
    (fun y iy c => by have a := ok y iy _ ⟨le_of_lt u0,le_of_lt g⟩ c;unfold EndSide at a;grind)
  have o := ok y jy r ⟨eq.1,by grind⟩ win
  unfold EndSide at o
  rw [show r=0 by grind] at eq
  exact ⟨w y,v,(s y jy).1,eq⟩
#print axioms zeroTie
end Race
end Tip
end Correct
