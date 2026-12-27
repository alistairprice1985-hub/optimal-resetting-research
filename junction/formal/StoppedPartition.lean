import StoppedDarboux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol
variable {A : R → R}


theorem Envelope.sample (q : Envelope F G S e C B) (b : 0≤h) (w : C*h≤e) (n : Nat) :
    ∃ t, Lower G ((n:R)*h) t ∧
      F ((n:R)*h)-F 0≤t+4*((n:R)*h)*e+2*h*B*(S 0-S ((n:R)*h)) := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.zero_mul]
    exact ⟨0,.start,by grind⟩
  | succ n ih =>
    obtain ⟨t,y,i⟩:=ih
    obtain ⟨x,v,z⟩:=q.probe y.nn b w
    have h₀ : (n:R)*h≤(n:R)*h+h:=by grind
    rw [Semiring.natCast_succ,show ((n:R)+1)*h=(n:R)*h+h by grind]
    exact ⟨_,Lower.step y h₀ v,by grind (ematch := 0)⟩

theorem Envelope.drop (q : Envelope F G S e C B) (a : 0≤x) (l : 0≤y) (b : 0≤h) (w : B*h≤e) :
    h*B*(S x-S y)≤e := by
  have i:=(q.range x a).2
  have j:=(q.range y l).1
  have :=mul_le_mul_of_nonneg_left (show S x-S y≤1 by grind) (mul_nonneg b q.bound)
  grind

theorem smallCost (l : ∀ e,0<e → x≤y+e*B) : x≤y := by
  by_cases i : 0<B
  · apply Classical.byContradiction
    intro q
    have t :=mul_pos (show 0<(x-y)/2 by grind) (inv_pos_iff.mpr i)
    have h:=l _ t
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one] at h
    grind
  have :=l 1 zero_lt_one;grind
#print axioms Envelope.sample

end Stopped
