import TaperTilt
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

theorem skewId (l : 0<plusY y) (d : R) : skew d y*plusY y=d*lessY y := by
  have := Field.inv_mul_cancel (show plusY y≠0 by grind)
  unfold skew;grind

theorem rateId (l : 0<lessY y) (t d : R) :
    (lessY y)^2*rate t d y=t*((plusY y)^2-d^2*(lessY y)^2) := by
  have i := Field.mul_inv_cancel (show lessY y≠0 by grind)
  have := congrArg (fun a => a^2) i
  unfold rate;grind

theorem etaId (l : 0<plusY y) (d : R) : plusY y*eta d y=d^2*(lessY y)^2 := by
  have := Field.mul_inv_cancel (show plusY y≠0 by grind)
  unfold eta;grind

theorem thetaId (l : 0<plusY y) (d : R) :
    plusY y*theta d y=skew d y*d^2*(lessY y)^2 := by
  have := Field.mul_inv_cancel (show plusY y≠0 by grind)
  unfold skew theta;grind

theorem Window.skewCap (w₀ : Window S δ n D d t h) (v : S y) :
    0<skew d y ∧ skew d y≤1 ∧ d≤plusY y ∧ lessY y≤2 := by
  obtain ⟨l,r⟩:=w₀.side v
  have k:=skewId l d
  have a:=w₀.left
  have b:=(w₀.real y v).2.2
  have e : plusY y+lessY y=2 := by unfold plusY lessY;grind
  refine ⟨mul_pos (mul_pos a r) (inv_pos_iff.mpr l),?_,?_,by grind⟩
  · exact (mul_le_mul_iff_of_pos_right l).mp (by grind)
  by_cases j : 1≤lessY y
  · have := mul_le_mul_of_nonneg_left j (le_of_lt a);grind
  have :=w₀.tiny;grind

theorem crossEq (t u v d η θ r q : R)
    (w : u*η=d^2*v^2) (l : u*θ=q*d^2*v^2)
    (s : v^2*r=t*(u^2-d^2*v^2)) (c : q*u=d*v) :
    t*u*(η+θ)=v^2*t*d^2*(1+q) ∧ t*u*(u-η)=v^2*r ∧ t*u*(d*v-θ)=v^2*(q*r) := by
  constructor
  · rw [show t*u*(η+θ)=t*(u*η+u*θ) by grind,w,l];grind
  constructor
  · rw [s,show t*u*(u-η)=t*(u^2-u*η) by grind,w]
  rw [←c,show t*u*(q*u-θ)=t*(q*u^2-u*θ) by grind,l,show v^2*(q*r)=q*(v^2*r) by grind,s]
  grind

end Optical.Taper
