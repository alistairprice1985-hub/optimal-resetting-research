import RippleKernel
import BrouwerBasic

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

/-- A finite expansion. Keeping terms separate avoids any need to combine
coefficients after a product. -/
inductive Rep : Nat → R → (R → R) → Prop where
  | atom (k : Nat) (x a : R) (l : -a≤x) (r : x≤a) : Rep k a (fun t => x*t^k)
  | sum {n : Nat} {a b : R} {F G : R → R} (u : Rep n a F) (v : Rep n b G) :
    Rep n (a+b) (fun t => F t+G t)
  | more {n m : Nat} {a b : R} {F : R → R} (u : Rep n a F) (i : n≤m) (j : a≤b) :
    Rep m b F

namespace Rep

theorem nn (p : Rep n a F) : 0≤a := by induction p <;> grind

theorem atomMul (p : Rep n a F) (k : Nat) (l : -b≤x) (u : x≤b) :
    Rep (k+n) (b*a) (fun t => x*t^k*F t) := by
  have v : 0≤b := by grind
  induction p with
  | atom j y c s t =>
    have h := Brouwer.Scalar.mulBound v (show 0≤c by grind) l u s t
    rw [show (fun z:R => x*z^k*(y*z^j))=(fun z:R => x*y*z^(k+j)) by
      funext; rw [Semiring.pow_add];grind]
    exact Rep.atom _ _ _ h.1 h.2
  | @sum d c e G H p q ih jh =>
    rw [show (fun z => x*z^k*(G z+H z))=(fun z => x*z^k*G z+x*z^k*H z) by funext;grind,
      show b*(c+e)=b*c+b*e by grind]
    exact ih.sum jh
  | more h i j ih => exact ih.more (by omega) (mul_le_mul_of_nonneg_left j v)

theorem times (p : Rep n a F) (q : Rep m b G) :
    Rep (n+m) (a*b) (fun t => F t*G t) := by
  induction p with
  | atom j y c s t => exact q.atomMul j s t
  | @sum d c e H J p r ih jh =>
    rw [show (fun z => (H z+J z)*G z)=(fun z => H z*G z+J z*G z) by funext;grind,
      show (c+e)*b=c*b+e*b by grind]
    exact ih.sum jh
  | more h i j ih => exact ih.more (by omega) (mul_le_mul_of_nonneg_right j q.nn)

theorem fixed (x a : R) (l : -a≤x) (u : x≤a) : Rep n a (fun _ => x) := by
  have p := (Rep.atom 0 x a l u).more (Nat.zero_le n) (le_refl a)
  simpa only [Semiring.pow_zero,Semiring.mul_one] using p

theorem square (p : Rep n a F) : Rep (2*n) (a*a) (fun t => F t^2) := by
  have h := p.times p
  rw [show n+n=2*n by omega,show (fun t => F t*F t)=(fun t => F t^2) by funext;grind] at h
  exact h

theorem scale (p : Rep n a F) (l : -b≤x) (u : x≤b) :
    Rep n (b*a) (fun t => x*F t) := by
  have h := (fixed (n:=0) x b l u).times p
  rw [Nat.zero_add] at h; exact h

end Rep
end Ripple

