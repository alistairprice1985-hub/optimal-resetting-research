import PreciseWindows
import PreciseSlow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

structure Size (K D:R) (p j:Nat) : Prop where
  nn:0≤D
  room:3≤j
  possible:384*K*D^2≤(2^j*((p:R)+1)^2)^2

theorem arrange (g:Size K D p j) (hz:0<Z) (ub:Z^2≤384*K) :
    ∃ t:R,0<t ∧ 32*t^2≤Z^2 ∧ t*D≤(p:R)+1 ∧ Z≤(2^j*t)*((p:R)+1) := by
  have i:=cast_nn (R:=R) p
  have u:=High.pow_mono (show (1:R)≤2 by grind) g.room
  have k:8≤(2:R)^j:=by grind
  have q:1≤(p:R)+1:=by grind
  let v:=Z*(8:R)⁻¹
  have ev:8*v=Z:=by
    unfold v
    rw [show 8*(Z*(8:R)⁻¹)=Z*(8*8⁻¹) by grind,Field.mul_inv_cancel (by grind),Semiring.mul_one]
  have w:0<v:=by grind
  have e:32*v^2≤Z^2:=by have :=sq_nonneg (a:=v);grind
  by_cases h:v*D≤(p:R)+1
  · refine ⟨v,w,e,h,?_⟩
    have := mul_le_mul_of_nonneg_left q (le_of_lt (mul_pos (show 0<(2:R)^j by grind) w))
    have := mul_le_mul_of_nonneg_right k (le_of_lt w)
    grind
  have dp:0<D:=by
    have :=g.nn
    by_cases a:D=0
    · rw [a,Semiring.mul_zero] at h;grind
    grind
  let t:=((p:R)+1)*D⁻¹
  have i₀:0<t:=mul_pos (by grind) (inv_pos_iff.mpr dp)
  have a:t*D=(p:R)+1:=by
    unfold t
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have r:t≤v:=(mul_le_mul_iff_of_pos_right dp).mp (by grind)
  have b:=powWeak (le_of_lt i₀) r 2
  have y:=mul_le_mul_of_nonneg_right ub (sq_nonneg (a:=D))
  have l:=Count.ordered (mul_pos hz dp) (mul_pos (show 0<(2:R)^j by grind)
    (square (show 0<(p:R)+1 by grind))) (by rw [Moments.pow_mul_base];exact le_trans y g.possible)
  refine ⟨t,i₀,by grind,by rw [a];exact le_refl _,?_⟩
  apply (mul_le_mul_iff_of_pos_right dp).mp
  rw [show 2^j*t*((p:R)+1)*D=2^j*((p:R)+1)*(t*D) by grind,a]
  exact le_trans l (by rw [Semiring.pow_succ,Semiring.pow_one,Semiring.mul_assoc];exact le_refl _)
#print axioms arrange

end Prism.Precision
