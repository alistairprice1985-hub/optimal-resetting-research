import CorrectPositive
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
structure Range {u : Nat → Tip R} (j : Race u) (V a b δ : R) : Prop where
  vp : 0<V
  gap : j.D*V<j.H
  dp : 0<δ
  ap : 0<a
  ab : a<b
  l : 4*j.g*a<(j.H-j.D*V)^2
  h : (j.H-j.D*V)^2<4*j.g*b
  safe : 1<3*(a-(j.H+1)*δ)*V^2*j.B
theorem range (q : 64*j.D^2*j.g<3*j.B*j.H^4) : ∃ V a b δ, Range j V a b δ := by
  obtain ⟨u,v,h,i,p,_,_,r⟩ := brackets j.hp j.dp j.gp q
  have vp := lt_trans h i
  have z : 0<3*v^2*j.B := by have := mul_pos (mul_pos vp vp) j.bp;grind
  obtain ⟨b,a,t,ab,x,y⟩ := straddle z (show 0<4*j.g by have := j.gp;grind) r
  have ap : 0<a := (mul_lt_mul_iff_of_pos_left z).mp (by grind)
  have e : 0<3*v^2*j.B*(j.H+1) := mul_pos z (by have := j.hp;grind)
  obtain ⟨δ,m⟩ := divide (show 0<2*(3*v^2*j.B*(j.H+1)) by grind) (3*v^2*j.B*a-1)
  have dp : 0<δ := (mul_lt_mul_iff_of_pos_left (show 0<2*(3*v^2*j.B*(j.H+1)) by grind)).mp
    (by grind)
  exact ⟨v,a,b,δ,vp,p,dp,ap,ab,x,y,by grind⟩

variable {a b δ : R}
theorem Range.permits (h : Range j V a b δ) (l : a≤J) :
    1<3*(J-(j.H+1)*δ)*V^2*j.B := by
  have := h.safe
  have := mul_le_mul_of_nonneg_right l (mul_nonneg (sq_nonneg (a:=V)) (le_of_lt j.bp))
  grind
#print axioms range
end Race
end Tip
end Correct
