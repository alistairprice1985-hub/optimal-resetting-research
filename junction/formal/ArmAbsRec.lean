import ArmAbsStencil
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open Tower

theorem start (i:Nat) : Stencil (fun F:Nat → R=>norm F i) i := by
  constructor
  · intro u v x;unfold norm;grind
  · intro u v e;unfold norm;rw [e i (le_refl _)]
  · intro u;unfold norm;rw [pad,if_pos (le_refl _),Nat.sub_self]

theorem advance {L U:(Nat → R) → R} (l:Stencil L n) (u:Stencil U (n+1)) (x:R) :
    Stencil (fun F=>U F-x*L F) (n+1) := by
  constructor
  · intro f g t;dsimp only;rw [l.lin,u.lin];grind
  · intro f g e;dsimp only;rw [l.localEq f g (fun i h=>e i (by omega)),u.localEq f g e]
  · intro f
    have h := l.localEq (pad (n+1) f) (pad n (fun _=>0)) (by
      intro j p;rw [pad,if_neg (by omega),pad];split <;> rfl)
    rw [l.last] at h
    rw [h,u.last];grind

theorem pairStencil (P Q:R) (i:Nat) :
    Stencil (fun F=>jump Q (jump P (norm F)) i) (i+2) :=
  advance (advance (start i) (start (i+1)) P) (advance (start (i+1)) (start (i+2)) P) Q

theorem fourStencil (P Q:R) (i:Nat) :
    Stencil (fun F=>four P Q (norm F) i) (i+4) :=
  advance (advance (pairStencil P Q i) (pairStencil P Q (i+1)) P)
    (advance (pairStencil P Q (i+1)) (pairStencil P Q (i+2)) P) Q

theorem Data.recPos (d:Data f) (hc:CompleteUnit R) (i:Nat) :
    0<four (d.p^2) (d.q^2) (norm d.a) i :=
  (fourStencil _ _ i).pos d (fun k=>kernelSigns hc ⟨d.lo,d.hi⟩ k i)

def wg (U V:Nat → R) (i:Nat) := U (i+1)*V i-U i*V (i+1)

theorem normalized (p q:R) (i:Nat) : norm (den q p) i=q^(2*i)+p^(2*i) := by
  have h := Field.mul_inv_cancel (show (fac (2*i):R)≠0 by have := Tower.pos (R:=R) (2*i);grind)
  rw [norm,den,Clear.coeffs,Clear.coeffs];grind

theorem Data.bp (d:Data f) (i:Nat) : 0<den d.q d.p i := by
  have h := power_pos d.qp (2*i);have := Reflect.evenPos d.p i
  apply (mul_lt_mul_iff_of_pos_left (Tower.pos (R:=R) (2*i))).mp
  rw [Semiring.mul_zero,←norm,normalized];grind

theorem Data.nbp (d:Data f) (i:Nat) : 0<norm (den d.q d.p) i :=
  mul_pos (Tower.pos _) (d.bp i)

theorem recurrence (p q:R) (F:Nat → R) (i:Nat) :
    jump (p^2*q^2) (wg F (norm (den q p))) i=
      jump (q^2) (jump (p^2) F) i *norm (den q p) (i+1) := by
  simp only [jump,wg,normalized]
  rw [show 2*(i+1+1)=2*i+4 by omega,show 2*(i+1)=2*i+2 by omega,
    Semiring.pow_add q (2*i) 4,Semiring.pow_add p (2*i) 4,
    Semiring.pow_add q (2*i) 2,Semiring.pow_add p (2*i) 2]
  grind
end ArmAbs
